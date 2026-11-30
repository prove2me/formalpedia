-- Prove2me | solution 1 for ShiAuthentication.BA.broadcast_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:59:49.129373+00:00
-- url     : https://prove2.me/submissions/a764a20e-ca37-4bd9-b05f-76b92cb70fed

import Definitions.hex_9f.hex_12.Def_ShiAuthentication_BA_Execution

set_option autoImplicit false



namespace ShiAuthentication.BA.OBS

open ShiAuthentication.BA

/-! ## Generic: traces defined by recursion on rounds -/

def histFix {X : Type} (d : X) (F : ℕ → (ℕ → X) → X) : ℕ → List X
  | 0 => []
  | r + 1 => histFix d F r ++ [F r (fun r' => (histFix d F r).getD r' d)]

def fixR {X : Type} (d : X) (F : ℕ → (ℕ → X) → X) (r : ℕ) : X :=
  (histFix d F (r + 1)).getD r d

theorem histFix_length {X : Type} (d : X) (F : ℕ → (ℕ → X) → X) (r : ℕ) :
    (histFix d F r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [histFix, ih]

theorem histFix_getD {X : Type} (d : X) (F : ℕ → (ℕ → X) → X) (r' m : ℕ) (h : r' < m) :
    (histFix d F m).getD r' d = fixR d F r' := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
    · rw [← ih h']
      simp only [histFix]
      rw [List.getD_append _ _ _ _ (by rw [histFix_length]; exact h')]
    · subst h'; rfl

theorem fixR_eq {X : Type} (d : X) (F : ℕ → (ℕ → X) → X)
    (hloc : ∀ r (g g' : ℕ → X), (∀ r' < r, g r' = g' r') → F r g = F r g') (r : ℕ) :
    fixR d F r = F r (fixR d F) := by
  have h1 : fixR d F r = F r (fun r' => (histFix d F r).getD r' d) := by
    simp only [fixR, histFix]
    rw [List.getD_append_right _ _ _ _ (by rw [histFix_length])]
    simp [histFix_length]
  rw [h1]
  apply hloc
  intro r' hr'
  exact histFix_getD d F r' r hr'

/-! ## Generic: Dolev–Yao facts -/

theorem derivable_mono {cap : ℕ → Prop} {K K' : Set Msg} (h : K ⊆ K') {m : Msg}
    (hd : Derivable cap K m) : Derivable cap K' m := by
  induction hd with
  | known hm => exact .known (h hm)
  | num k => exact .num k
  | key k => exact .key k
  | nil => exact .nil
  | cons _ _ iha ihb => exact .cons iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | body _ ih => exact .body ih
  | sign hc _ ih => exact .sign hc ih

theorem eval_derivable (cap : ℕ → Prop) (K : Set Msg) (own : ℕ) (hown : cap own) (v : View)
    (hv : ∀ r i m, (v.getD r []).getD i none = some m → Derivable cap K m) (e : Expr) :
    Derivable cap K (e.eval own v) := by
  induction e with
  | num k => exact .num k
  | key k => exact .key k
  | nil => exact .nil
  | cons a b iha ihb => exact .cons iha ihb
  | recv r i =>
    simp only [Expr.eval]
    cases h : (v.getD r []).getD i none with
    | none => exact .nil
    | some m => exact hv r i m h
  | fst a ih =>
    simp only [Expr.eval]
    split
    · next x y h => rw [h] at ih; exact .fst ih
    · exact .nil
  | snd a ih =>
    simp only [Expr.eval]
    split
    · next x y h => rw [h] at ih; exact .snd ih
    · exact .nil
  | body a ih =>
    simp only [Expr.eval]
    split
    · next k m h => rw [h] at ih; exact .body ih
    · exact .nil
  | signOwn a ih => exact .sign hown ih

/-! ## Generic: outputs depend only on initial data and views -/

theorem outputs_congr {n : ℕ} {O : Type} (P : Protocol O) (s s' : Setup n) (tr tr' : Trace n)
    (j j' : Fin n) (hi : s.init j = s'.init j') (hv : ∀ r, viewAt tr j r = viewAt tr' j' r)
    (o : O) : Outputs P s tr j o ↔ Outputs P s' tr' j' o := by
  simp only [Outputs, hi, hv]

theorem outputs_of_decided {n : ℕ} {O : Type} (P : Protocol O) (s : Setup n) (tr : Trace n)
    (j : Fin n) (T : ℕ) (h : DecidedBy P s tr j T) : ∃ o, Outputs P s tr j o := by
  classical
  have hex : ∃ r, (P.decide (s.init j) (viewAt tr j r)).isSome = true := by
    obtain ⟨r, -, hr⟩ := h; exact ⟨r, hr⟩
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
  refine ⟨o, Nat.find hex, ho, fun r' hr' => ?_⟩
  have := Nat.find_min hex hr'
  simpa using this

/-! ## Views built from a message function -/

theorem view_getD {n : ℕ} (r : ℕ) (f : ℕ → Fin n → Option Msg) (r' i : ℕ) :
    ((((List.range r).map fun r'' => (List.finRange n).map fun q => f r'' q) : View).getD r'
      []).getD i none = if h : r' < r ∧ i < n then f r' ⟨i, h.2⟩ else none := by
  by_cases h1 : r' < r
  · by_cases h2 : i < n
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1, h1, h2]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1, h1, h2]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, h1]

theorem encNat_length_le (k : ℕ) : (encNat k).length ≤ 2 * k + 1 := by
  have h1 : (encNat k).length = 2 * (Nat.bits k).length + 1 := by
    simp only [encNat, List.length_append, List.length_flatMap, List.length_cons,
      List.length_nil]
    simp [mul_comm]
  have h2 : (Nat.bits k).length ≤ k := by
    rw [Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self
  omega

end ShiAuthentication.BA.OBS



namespace ShiAuthentication.BA.OBS

open ShiAuthentication.BA

/-! ## Role tables. Roles: 0 = A, 1 = B, 2 = C, 3 = Z0, 4 = Z1, 5 = Z2.
Executions / copies: `Fin 3`. -/

/-- Is a party of role `r` honest in execution `i`? -/
def inH (i : Fin 3) (r : Fin 6) : Bool :=
  match i.val, r.val with
  | 0, 0 => true | 0, 2 => true | 0, 3 => true
  | 1, 0 => true | 1, 1 => true | 1, 4 => true
  | 2, 1 => true | 2, 2 => true | 2, 5 => true
  | _, _ => false

/-- The copy (instance) of a party of role `r` used in execution `i`. -/
def cpR (i : Fin 3) (r : Fin 6) : Fin 3 :=
  match r.val with
  | 0 => 0 | 1 => 2 | 2 => i | 3 => 0 | 4 => 1 | _ => 2

/-- Key offset: designated key of party `p` in execution `i` is `3p + eps`. -/
def eps (i : Fin 3) (r : Fin 6) (ha : Bool) : ℕ :=
  match r.val, i.val with
  | 2, 0 => 0
  | 2, 2 => 1
  | 2, _ => if ha then 0 else 1
  | _, _ => 0

/-- The copy of a party of role `rq` connected to the instance `(rp, k)`. -/
def recvR (rp : Fin 6) (k : Fin 3) (rq : Fin 6) : Option (Fin 3) :=
  if inH 0 rp && decide (cpR 0 rp = k) && inH 0 rq then some (cpR 0 rq)
  else if inH 1 rp && decide (cpR 1 rp = k) && inH 1 rq then some (cpR 1 rq)
  else if inH 2 rp && decide (cpR 2 rp = k) && inH 2 rq then some (cpR 2 rq)
  else none

theorem recvR_eq : ∀ (i : Fin 3) (rp : Fin 6) (k : Fin 3) (rq : Fin 6), inH i rp = true →
    cpR i rp = k → inH i rq = true → recvR rp k rq = some (cpR i rq) := by decide

theorem recvR_active : ∀ (rp : Fin 6) (k : Fin 3) (rq : Fin 6) (k' : Fin 3),
    recvR rp k rq = some k' → ∃ j : Fin 3, inH j rq = true ∧ cpR j rq = k' := by decide

theorem eps_ne : ∀ (i j : Fin 3) (rp : Fin 6) (ha : Bool), inH i rp = true → inH j rp = true →
    cpR j rp ≠ cpR i rp → eps i rp ha ≠ eps j rp ha := by decide

theorem eps_table : ∀ (i : Fin 3) (rp rx : Fin 6) (ha : Bool), inH i rp = true →
    (rx = 2 → rp = 0 → ha = true) → (rx = 2 → rp = 1 → ha = false) →
    eps i rx ha = eps (cpR i rp) rx ha := by decide

theorem eps_le : ∀ (i : Fin 3) (r : Fin 6) (ha : Bool), eps i r ha ≤ 1 := by decide

theorem cpR_two : ∀ i : Fin 3, cpR i 2 = i := by decide

/-! ## The world -/

structure W (n : ℕ) where
  t : ℕ
  mode : Knowledge
  G : AuthGraph n
  S : Fin n
  A : Finset (Fin n)
  B : Finset (Fin n)
  C : Finset (Fin n)
  Z0 : Finset (Fin n)
  Z1 : Finset (Fin n)
  κ : ℕ

namespace W

variable {n : ℕ} (w : W n)

def role (p : Fin n) : Fin 6 :=
  if p ∈ w.A then 0 else if p ∈ w.B then 1 else if p ∈ w.C then 2
  else if p ∈ w.Z0 then 3 else if p ∈ w.Z1 then 4 else 5

def hA (p : Fin n) : Bool := decide ((w.G.verifiers p ∩ w.A).Nonempty)

def vkE (i : Fin 3) (p : Fin n) : ℕ := 3 * p.val + eps i (w.role p) (w.hA p)

def FE (i : Fin 3) : Finset (Fin n) := Finset.univ.filter (fun p => inH i (w.role p) = false)

def cE (i : Fin 3) : Bool := decide (i = 2)

def sE (i : Fin 3) : Setup n := bbSetup w.mode w.G w.t (w.vkE i) w.S (cE i) (w.FE i) 0 w.κ

/-- An instance's view, built from a message function `g r u q` (message sent by instance `u`
in round `r` on the channel to party `q`). -/
def V (g : ℕ → Fin n × Fin 3 → Fin n → Option Msg) (u : Fin n × Fin 3) (r : ℕ) : View :=
  (List.range r).map fun r' => (List.finRange n).map fun q =>
    (recvR (w.role u.1) u.2 (w.role q)).bind fun k' => g r' (q, k') u.1

def stepF (P : Protocol Bool) (r : ℕ) (g : ℕ → Fin n × Fin 3 → Fin n → Option Msg) :
    Fin n × Fin 3 → Fin n → Option Msg := fun u q =>
  ((P.send ((w.sE u.2).init u.1) (w.V g u r)).getD q.val none).map
    (Expr.eval (w.vkE u.2 u.1) (w.V g u r))

def M (P : Protocol Bool) : ℕ → Fin n × Fin 3 → Fin n → Option Msg :=
  fixR (fun _ _ => none) (w.stepF P)

def tr (P : Protocol Bool) (i : Fin 3) : Trace n := fun r p q =>
  if inH i (w.role p) = true then w.M P r (p, cpR i (w.role p)) q
  else (recvR (w.role q) (cpR i (w.role q)) (w.role p)).bind fun k' => w.M P r (p, k') q

theorem V_congr (g g' : ℕ → Fin n × Fin 3 → Fin n → Option Msg) (u : Fin n × Fin 3) (r : ℕ)
    (h : ∀ r' < r, g r' = g' r') : w.V g u r = w.V g' u r := by
  unfold V
  apply List.map_congr_left
  intro r' hr'
  rw [h r' (List.mem_range.1 hr')]

theorem M_eq (P : Protocol Bool) (r : ℕ) : w.M P r = w.stepF P r (w.M P) := by
  unfold M
  apply fixR_eq
  intro r g g' h
  unfold stepF
  funext u q
  rw [w.V_congr g g' u r h]

theorem view_honest (P : Protocol Bool) (i : Fin 3) (p : Fin n) (hp : inH i (w.role p) = true)
    (r : ℕ) : viewAt (w.tr P i) p r = w.V (w.M P) (p, cpR i (w.role p)) r := by
  unfold viewAt V
  apply List.map_congr_left
  intro r' _
  apply List.map_congr_left
  intro q _
  simp only [tr]
  split_ifs with hq
  · rw [recvR_eq i (w.role p) _ (w.role q) hp rfl hq]; rfl
  · rfl

end W

end ShiAuthentication.BA.OBS



namespace ShiAuthentication.BA.OBS

open ShiAuthentication.BA

namespace W

variable {n : ℕ} (w : W n)

theorem role_A {p : Fin n} (h : p ∈ w.A) : w.role p = 0 := by simp [role, h]

theorem role_B (hAB : Disjoint w.A w.B) {p : Fin n} (h : p ∈ w.B) : w.role p = 1 := by
  have : p ∉ w.A := fun h' => Finset.disjoint_left.1 hAB h' h
  simp [role, h, this]

theorem role_C (hAC : Disjoint w.A w.C) (hBC : Disjoint w.B w.C) {p : Fin n} (h : p ∈ w.C) :
    w.role p = 2 := by
  have h1 : p ∉ w.A := fun h' => Finset.disjoint_left.1 hAC h' h
  have h2 : p ∉ w.B := fun h' => Finset.disjoint_left.1 hBC h' h
  simp [role, h, h1, h2]

theorem mem_of_role0 {p : Fin n} (h : w.role p = 0) : p ∈ w.A := by
  unfold role at h; split_ifs at h <;> first | assumption | exact absurd h (by decide)

theorem mem_of_role1 {p : Fin n} (h : w.role p = 1) : p ∈ w.B := by
  unfold role at h; split_ifs at h <;> first | assumption | exact absurd h (by decide)

theorem mem_of_role2 {p : Fin n} (h : w.role p = 2) : p ∈ w.C := by
  unfold role at h; split_ifs at h <;> first | assumption | exact absurd h (by decide)

theorem eps_self (j : Fin 3) (rp : Fin 6) (ha : Bool) (hj : inH j rp = true) :
    eps (cpR j rp) rp ha = eps j rp ha :=
  (eps_table j rp rp ha hj (fun h h' => absurd (h.symm.trans h') (by decide))
    (fun h h' => absurd (h.symm.trans h') (by decide))).symm

theorem vkE_inj (i : Fin 3) : Function.Injective (w.vkE i) := by
  intro a b h
  have ha := eps_le i (w.role a) (w.hA a)
  have hb := eps_le i (w.role b) (w.hA b)
  simp only [vkE] at h
  exact Fin.ext (by omega)

theorem init_honest (hAB : Disjoint w.A w.B) (hAC : Disjoint w.A w.C) (hBC : Disjoint w.B w.C)
    (hS : w.S ∈ w.C) (h1 : ∀ x ∈ w.C, w.G.verifiers x ∩ w.A = ∅ ∨ w.G.verifiers x ∩ w.B = ∅)
    (i : Fin 3) (p : Fin n) (hp : inH i (w.role p) = true) :
    (w.sE i).init p = (w.sE (cpR i (w.role p))).init p := by
  have htab : ∀ x : Fin n, w.G.adj x p = true →
      w.vkE i x = w.vkE (cpR i (w.role p)) x := by
    intro x hx
    simp only [vkE]
    rw [eps_table i (w.role p) (w.role x) (w.hA x) hp ?_ ?_]
    · intro hx2 hp0
      have hxC := w.mem_of_role2 hx2
      have hpA := w.mem_of_role0 hp0
      simp only [hA, decide_eq_true_eq]
      exact ⟨p, by simp [AuthGraph.verifiers, hx, hpA]⟩
    · intro hx2 hp1
      have hxC := w.mem_of_role2 hx2
      have hpB := w.mem_of_role1 hp1
      simp only [hA, decide_eq_false_iff_not, Finset.not_nonempty_iff_eq_empty]
      rcases h1 x hxC with h | h
      · exact h
      · exfalso
        have : p ∈ w.G.verifiers x ∩ w.B := by simp [AuthGraph.verifiers, hx, hpB]
        rw [h] at this; simp at this
  have hown : w.vkE i p = w.vkE (cpR i (w.role p)) p := by
    simp only [vkE]; rw [eps_self i (w.role p) (w.hA p) hp]
  simp only [sE, bbSetup, Setup.init]
  congr 1
  · simp only [Setup.table]
    apply List.filterMap_congr
    intro x _
    split_ifs with hx
    · rw [htab x hx]
    · rfl
  · by_cases hpS : p = w.S
    · subst hpS
      rw [w.role_C hAC hBC hS, cpR_two]
    · simp [hpS]

theorem vkE_honest (i : Fin 3) (p : Fin n) (hp : inH i (w.role p) = true) :
    w.vkE i p = w.vkE (cpR i (w.role p)) p := by
  simp only [vkE]; rw [eps_self i (w.role p) (w.hA p) hp]

theorem mem_FE (i : Fin 3) (p : Fin n) : p ∈ w.FE i ↔ inH i (w.role p) = false := by
  simp [FE]

theorem inv (P : Protocol Bool) (i : Fin 3) : ∀ (r : ℕ) (p : Fin n) (k : Fin 3),
    (∃ j, inH j (w.role p) = true ∧ cpR j (w.role p) = k) →
    ¬ (inH i (w.role p) = true ∧ cpR i (w.role p) = k) →
    ∀ q m, w.M P r (p, k) q = some m →
      Derivable (advCap (w.sE i)) (advKnowledge (w.sE i) (w.tr P i) r) m := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro p k hact hnr q m hm
  rw [w.M_eq P r] at hm
  simp only [stepF] at hm
  obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 hm
  obtain ⟨j, hj, hjk⟩ := hact
  apply eval_derivable
  · -- capability of the simulated instance's key
    intro h hh heq
    have hh' : inH i (w.role h) = true := by
      have : h ∉ w.FE i := hh
      rw [w.mem_FE] at this; simpa using this
    have e1 := eps_le i (w.role h) (w.hA h)
    have e2 := eps_le k (w.role p) (w.hA p)
    change w.vkE i h = w.vkE k p at heq
    simp only [vkE] at heq
    have hhp : h = p := Fin.ext (by omega)
    subst hhp
    have heps : eps i (w.role h) (w.hA h) = eps k (w.role h) (w.hA h) := by omega
    rw [← hjk, eps_self j _ _ hj] at heps
    exact eps_ne i j (w.role h) (w.hA h) hh' hj
      (fun hc => hnr ⟨hh', hc.symm.trans hjk⟩) heps
  · intro r' i' m' hv
    unfold V at hv
    rw [view_getD] at hv
    split_ifs at hv with hlt
    obtain ⟨k'', hrk, hM⟩ := Option.bind_eq_some_iff.1 hv
    by_cases hrun : inH i (w.role ⟨i', hlt.2⟩) = true ∧ cpR i (w.role ⟨i', hlt.2⟩) = k''
    · apply Derivable.known
      refine ⟨r', hlt.1.le, ⟨i', hlt.2⟩, ?_, p, ?_⟩
      · change ⟨i', hlt.2⟩ ∉ w.FE i
        rw [w.mem_FE]; simp [hrun.1]
      · simp only [tr, hrun.1, if_true, hrun.2]; exact hM
    · have hact' := recvR_active _ _ _ _ hrk
      have := ih r' hlt.1 ⟨i', hlt.2⟩ k'' hact' hrun p m' hM
      refine derivable_mono ?_ this
      intro x ⟨r'', hr'', rest⟩
      exact ⟨r'', by omega, rest⟩

theorem isRun (hAB : Disjoint w.A w.B) (hAC : Disjoint w.A w.C) (hBC : Disjoint w.B w.C)
    (hS : w.S ∈ w.C) (h1 : ∀ x ∈ w.C, w.G.verifiers x ∩ w.A = ∅ ∨ w.G.verifiers x ∩ w.B = ∅)
    (P : Protocol Bool) (i : Fin 3) : IsRun P (w.sE i) (w.tr P i) := by
  constructor
  · intro r p q hp
    have hp' : inH i (w.role p) = true := by
      have : p ∉ w.FE i := hp
      rw [w.mem_FE] at this; simpa using this
    simp only [honestMsg]
    rw [w.view_honest P i p hp' r, w.init_honest hAB hAC hBC hS h1 i p hp']
    simp only [tr, hp', if_true]
    rw [w.M_eq P r]
    simp only [stepF]
    change _ = Option.map (Expr.eval (w.vkE i p) _) _
    rw [w.vkE_honest i p hp']
  · intro r p q hp _ m hm
    have hp' : inH i (w.role p) = false := (w.mem_FE i p).1 hp
    simp only [tr, hp'] at hm
    simp only [Bool.false_eq_true, if_false] at hm
    obtain ⟨k', hk', hM⟩ := Option.bind_eq_some_iff.1 hm
    exact w.inv P i r p k' (recvR_active _ _ _ _ hk') (fun h => by simp [hp'] at h) q m hM

end W

end ShiAuthentication.BA.OBS



namespace ShiAuthentication.BA.OBS

open ShiAuthentication.BA

namespace W

variable {n : ℕ} (w : W n)

theorem core (hAB : Disjoint w.A w.B) (hAC : Disjoint w.A w.C) (hBC : Disjoint w.B w.C)
    (hS : w.S ∈ w.C) (h1 : ∀ x ∈ w.C, w.G.verifiers x ∩ w.A = ∅ ∨ w.G.verifiers x ∩ w.B = ∅)
    (hAne : w.A.Nonempty) (hBne : w.B.Nonempty) (hFE : ∀ i, (w.FE i).card ≤ w.t)
    (henc : ∀ i, (w.sE i).EncodingOK) (P : Protocol Bool)
    (hP : SolvesBBEventually P w.mode w.t w.G w.S) : False := by
  have app : ∀ i : Fin 3, _ := fun i =>
    hP (w.vkE i) (w.vkE_inj i) (cE i) (w.FE i) (hFE i) 0 w.κ (henc i) (w.tr P i)
      (w.isRun hAB hAC hBC hS h1 P i)
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨b, hb⟩ := hBne
  have hra := w.role_A ha
  have hrb := w.role_B hAB hb
  have hrS := w.role_C hAC hBC hS
  have hFEiff : ∀ i p, p ∉ w.FE i ↔ inH i (w.role p) = true := by
    intro i p; rw [w.mem_FE]; simp
  have a0 : a ∉ w.FE 0 := (hFEiff 0 a).2 (by rw [hra]; rfl)
  have a1 : a ∉ w.FE 1 := (hFEiff 1 a).2 (by rw [hra]; rfl)
  have b1 : b ∉ w.FE 1 := (hFEiff 1 b).2 (by rw [hrb]; rfl)
  have b2 : b ∉ w.FE 2 := (hFEiff 2 b).2 (by rw [hrb]; rfl)
  have S0 : w.S ∉ w.FE 0 := (hFEiff 0 w.S).2 (by rw [hrS]; rfl)
  have S2 : w.S ∉ w.FE 2 := (hFEiff 2 w.S).2 (by rw [hrS]; rfl)
  -- outputs of a in Exec0 and b in Exec2
  obtain ⟨T, hT⟩ := (app 0).1 a a0
  obtain ⟨o, ho⟩ := outputs_of_decided P _ _ a T hT
  have hov : o = false := (app 0).2.2 S0 a a0 o ho
  obtain ⟨T', hT'⟩ := (app 2).1 b b2
  obtain ⟨o', ho'⟩ := outputs_of_decided P _ _ b T' hT'
  have hov' : o' = true := (app 2).2.2 S2 b b2 o' ho'
  -- transfer to Exec1
  have ha1 : Outputs P (w.sE 1) (w.tr P 1) a o := by
    refine (outputs_congr P (w.sE 1) (w.sE 0) (w.tr P 1) (w.tr P 0) a a ?_ ?_ o).2 ho
    · rw [w.init_honest hAB hAC hBC hS h1 1 a (by rw [hra]; rfl), hra]; rfl
    · intro r
      rw [w.view_honest P 1 a (by rw [hra]; rfl), w.view_honest P 0 a (by rw [hra]; rfl), hra]
      rfl
  have hb1 : Outputs P (w.sE 1) (w.tr P 1) b o' := by
    refine (outputs_congr P (w.sE 1) (w.sE 2) (w.tr P 1) (w.tr P 2) b b ?_ ?_ o').2 ho'
    · rw [w.init_honest hAB hAC hBC hS h1 1 b (by rw [hrb]; rfl), hrb]; rfl
    · intro r
      rw [w.view_honest P 1 b (by rw [hrb]; rfl), w.view_honest P 2 b (by rw [hrb]; rfl), hrb]
      rfl
  have := (app 1).2.1 a b a1 b1 o o' ha1 hb1
  rw [hov, hov'] at this
  exact Bool.false_ne_true this

end W

theorem card_FE_le {n : ℕ} (w : W n) (i : Fin 3) (U : Finset (Fin n))
    (hU : ∀ p ∈ U, inH i (w.role p) = true) : (w.FE i).card ≤ n - U.card := by
  have hsub : w.FE i ⊆ Finset.univ \ U := by
    intro p hp
    rw [W.mem_FE] at hp
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hpU; have := hU p hpU; rw [hp] at this; exact Bool.false_ne_true this
  have := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin] at this
  exact this

end ShiAuthentication.BA.OBS

open ShiAuthentication.BA ShiAuthentication.BA.OBS

theorem solution (n t : ℕ) (hn : 3 ≤ n) (ht : t < n) (G : AuthGraph n)
    (A B C : Finset (Fin n)) (hAne : A.Nonempty) (hBne : B.Nonempty) (hCne : C.Nonempty)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hAlo : (n : ℤ) - 2 * t ≤ A.card) (hBlo : (n : ℤ) - 2 * t ≤ B.card)
    (hClo : (n : ℤ) - 2 * t ≤ C.card)
    (hAhi : A.card ≤ t) (hBhi : B.card ≤ t) (hChi : C.card ≤ t)
    (hsum : 2 * (n : ℤ) - 3 * t ≤ (A.card : ℤ) + B.card + C.card)
    (S : Fin n) (hS : S ∈ C)
    (h1 : ∀ x ∈ C, G.verifiers x ∩ A = ∅ ∨ G.verifiers x ∩ B = ∅) :
    ∀ mode : Knowledge, ¬ ∃ P : Protocol Bool, SolvesBBEventually P mode t G S := by
  intro mode ⟨P, hP⟩
  classical
  set R : Finset (Fin n) := Finset.univ \ (A ∪ B ∪ C) with hRdef
  have hABC : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hAC, hBC⟩),
      Finset.card_union_of_disjoint hAB]
  have hR : R.card = n - (A.card + B.card + C.card) := by
    rw [hRdef, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hABC]
  have hABCn : A.card + B.card + C.card ≤ n := by
    rw [← hABC]; simpa using Finset.card_le_univ (A ∪ B ∪ C)
  obtain ⟨Z0, hZ0R, hZ0c⟩ := Finset.exists_subset_card_eq
    (s := R) (n := (n - t) - (A.card + C.card)) (by rw [hR]; omega)
  obtain ⟨Z1, hZ1R, hZ1c⟩ := Finset.exists_subset_card_eq
    (s := R \ Z0) (n := (n - t) - (A.card + B.card))
    (by rw [Finset.card_sdiff_of_subset hZ0R, hR, hZ0c]; omega)
  let w : W n := ⟨t, mode, G, S, A, B, C, Z0, Z1, 2 * (3 * n + t + 2) + 1⟩
  have notABC : ∀ p ∈ R, p ∉ A ∧ p ∉ B ∧ p ∉ C := by
    intro p hp; simp [hRdef] at hp; tauto
  have rZ0 : ∀ p ∈ Z0, w.role p = 3 := by
    intro p hp
    obtain ⟨h1', h2', h3'⟩ := notABC p (hZ0R hp)
    simp [W.role, w, h1', h2', h3', hp]
  have rZ1 : ∀ p ∈ Z1, w.role p = 4 := by
    intro p hp
    have hp' := hZ1R hp
    rw [Finset.mem_sdiff] at hp'
    obtain ⟨h1', h2', h3'⟩ := notABC p hp'.1
    simp [W.role, w, h1', h2', h3', hp, hp'.2]
  set Z2 := (R \ Z0) \ Z1 with hZ2def
  have rZ2 : ∀ p ∈ Z2, w.role p = 5 := by
    intro p hp
    simp only [hZ2def, Finset.mem_sdiff] at hp
    obtain ⟨h1', h2', h3'⟩ := notABC p hp.1.1
    simp [W.role, w, h1', h2', h3', hp.1.2, hp.2]
  have hZ2c : Z2.card = R.card - Z0.card - Z1.card := by
    rw [hZ2def, Finset.card_sdiff_of_subset hZ1R, Finset.card_sdiff_of_subset hZ0R]
  have dR : ∀ p ∈ R, ∀ X : Finset (Fin n), X ⊆ A ∪ B ∪ C → p ∉ X := by
    intro p hp X hX hpX
    have := hX hpX; simp [hRdef] at hp; simp at this; tauto
  have hFE : ∀ i, (w.FE i).card ≤ w.t := by
    intro i
    fin_cases i
    · have hU : ∀ p ∈ A ∪ C ∪ Z0, inH 0 (w.role p) = true := by
        intro p hp
        simp only [Finset.mem_union] at hp
        rcases hp with (hp | hp) | hp
        · rw [W.role_A w hp]; rfl
        · rw [W.role_C w hAC hBC hp]; rfl
        · rw [rZ0 p hp]; rfl
      have hc : (A ∪ C ∪ Z0).card = A.card + C.card + Z0.card := by
        rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hAC]
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_left.2 fun p hpA hpZ => (notABC p (hZ0R hpZ)).1 hpA,
          Finset.disjoint_left.2 fun p hpC hpZ => (notABC p (hZ0R hpZ)).2.2 hpC⟩
      have := card_FE_le w 0 _ hU
      rw [hc, hZ0c] at this
      show (w.FE 0).card ≤ t
      omega
    · have hU : ∀ p ∈ A ∪ B ∪ Z1, inH 1 (w.role p) = true := by
        intro p hp
        simp only [Finset.mem_union] at hp
        rcases hp with (hp | hp) | hp
        · rw [W.role_A w hp]; rfl
        · rw [W.role_B w hAB hp]; rfl
        · rw [rZ1 p hp]; rfl
      have hc : (A ∪ B ∪ Z1).card = A.card + B.card + Z1.card := by
        rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hAB]
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_left.2 fun p hpA hpZ =>
            (notABC p (Finset.mem_sdiff.1 (hZ1R hpZ)).1).1 hpA,
          Finset.disjoint_left.2 fun p hpB hpZ =>
            (notABC p (Finset.mem_sdiff.1 (hZ1R hpZ)).1).2.1 hpB⟩
      have := card_FE_le w 1 _ hU
      rw [hc, hZ1c] at this
      show (w.FE 1).card ≤ t
      omega
    · have hU : ∀ p ∈ B ∪ C ∪ Z2, inH 2 (w.role p) = true := by
        intro p hp
        simp only [Finset.mem_union] at hp
        rcases hp with (hp | hp) | hp
        · rw [W.role_B w hAB hp]; rfl
        · rw [W.role_C w hAC hBC hp]; rfl
        · rw [rZ2 p hp]; rfl
      have hZ2R : Z2 ⊆ R := fun p hp => by
        simp only [hZ2def, Finset.mem_sdiff] at hp; exact hp.1.1
      have hc : (B ∪ C ∪ Z2).card = B.card + C.card + Z2.card := by
        rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hBC]
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_left.2 fun p hpB hpZ => (notABC p (hZ2R hpZ)).2.1 hpB,
          Finset.disjoint_left.2 fun p hpC hpZ => (notABC p (hZ2R hpZ)).2.2 hpC⟩
      have := card_FE_le w 2 _ hU
      rw [hc, hZ2c, hR, hZ0c, hZ1c] at this
      show (w.FE 2).card ≤ t
      omega
  have henc : ∀ i, (w.sE i).EncodingOK := by
    intro i
    refine ⟨by simp [W.sE, bbSetup, w], ?_, ?_, ?_, ?_⟩
    · have := encNat_length_le n; simp only [W.sE, bbSetup, w]; omega
    · have := encNat_length_le t; simp only [W.sE, bbSetup, w]; omega
    · simp [W.sE, bbSetup, w, encNat]
    · intro p
      have h1' := encNat_length_le (w.vkE i p)
      have h2' : w.vkE i p ≤ 3 * n + 1 := by
        have := eps_le i (w.role p) (w.hA p)
        have := p.isLt
        simp only [W.vkE]; omega
      simp only [W.sE, bbSetup]
      show (encNat (w.vkE i p)).length ≤ 2 * (3 * n + t + 2) + 1
      omega
  exact W.core w hAB hAC hBC hS h1 hAne hBne hFE henc P hP
