-- Prove2me | solution 1 for AlmostLinearModComp.Composition.U.machine_of_cook
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:32:13.151168+00:00
-- url     : https://prove2.me/submissions/fe34307a-993f-494b-b32b-a8367aa1a3ef

import Definitions.hex_d7.hex_4c.Def_AlmostLinearModComp_Composition_Uniformity
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

namespace AlmostLinearModComp.Composition.U.B2

open AlmostLinearModComp.Composition

structure Cfg (S : Type) where
  st : Option S
  left : List (Fin 3)
  head : Fin 3
  right : List (Fin 3)

variable {S : Type}

def step (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (c : Cfg S) : Cfg S :=
  match c.st with
  | none => c
  | some s => match δ s c.head with
    | none => { c with st := none }
    | some (s', w, d) =>
      if d then
        { st := some s', left := w :: c.left, head := c.right.headD 0, right := c.right.drop 1 }
      else
        { st := some s', left := c.left.drop 1, head := c.left.headD 0, right := w :: c.right }

def run (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (c : Cfg S) : ℕ → Cfg S
  | 0 => c
  | t + 1 => run δ (step δ c) t

theorem run_add (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (c : Cfg S) (a b : ℕ) :
    run δ c (a + b) = run δ (run δ c a) b := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih => rw [Nat.add_right_comm]; simp [run, ih]

theorem run_succ' (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (c : Cfg S) (a : ℕ) :
    run δ c (a + 1) = step δ (run δ c a) := by
  rw [run_add]; rfl

theorem run_one (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (c : Cfg S) :
    run δ c 1 = step δ c := rfl

theorem step_halted (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (c : Cfg S) (h : c.st = none) :
    step δ c = c := by
  unfold step; rw [h]

theorem run_halted (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (c : Cfg S) (h : c.st = none)
    (t : ℕ) : run δ c t = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ', ih, step_halted δ c h]

theorem step_R (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (s s' : S) (l : List (Fin 3))
    (h : Fin 3) (r : List (Fin 3)) (w : Fin 3) (hδ : δ s h = some (s', w, true)) :
    step δ ⟨some s, l, h, r⟩ = ⟨some s', w :: l, r.headD 0, r.drop 1⟩ := by
  simp [step, hδ]

theorem step_L (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (s s' : S) (l : List (Fin 3))
    (h : Fin 3) (r : List (Fin 3)) (w : Fin 3) (hδ : δ s h = some (s', w, false)) :
    step δ ⟨some s, l, h, r⟩ = ⟨some s', l.drop 1, l.headD 0, w :: r⟩ := by
  simp [step, hδ]

theorem step_H (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (s : S) (l : List (Fin 3))
    (h : Fin 3) (r : List (Fin 3)) (hδ : δ s h = none) :
    step δ ⟨some s, l, h, r⟩ = ⟨none, l, h, r⟩ := by
  simp [step, hδ]

def hd (L : List (Fin 3)) : Fin 3 := L.headD 0
def tl (L : List (Fin 3)) : List (Fin 3) := L.drop 1

@[simp] theorem hd_nil : hd [] = 0 := rfl
@[simp] theorem tl_nil : tl [] = [] := rfl
@[simp] theorem hd_cons (a : Fin 3) (L : List (Fin 3)) : hd (a :: L) = a := rfl
@[simp] theorem tl_cons (a : Fin 3) (L : List (Fin 3)) : tl (a :: L) = L := rfl

theorem walkR (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (s : S)
    (hδ : ∀ x : Fin 3, x ≠ 0 → δ s x = some (s, x, true))
    (u v l : List (Fin 3)) (hu : ∀ x ∈ u, x ≠ 0) :
    run δ ⟨some s, l, hd (u ++ v), tl (u ++ v)⟩ u.length =
      ⟨some s, u.reverse ++ l, hd v, tl v⟩ := by
  induction u generalizing l with
  | nil => rfl
  | cons a u ih =>
    have ha : a ≠ 0 := hu a (by simp)
    show run δ (step δ _) u.length = _
    rw [show hd ((a :: u) ++ v) = a from rfl, step_R δ s s l a _ a (hδ a ha)]
    have := ih (a :: l) (fun x hx => hu x (by simp [hx]))
    simp only [List.cons_append, tl_cons] at this ⊢
    rw [show (u ++ v).headD 0 = hd (u ++ v) from rfl, show (u ++ v).drop 1 = tl (u ++ v) from rfl,
      this]
    simp

theorem walkL (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (s : S)
    (hδ : ∀ x : Fin 3, x ≠ 0 → δ s x = some (s, x, false))
    (u v r : List (Fin 3)) (hu : ∀ x ∈ u, x ≠ 0) :
    run δ ⟨some s, tl (u ++ v), hd (u ++ v), r⟩ u.length =
      ⟨some s, tl v, hd v, u.reverse ++ r⟩ := by
  induction u generalizing r with
  | nil => rfl
  | cons a u ih =>
    have ha : a ≠ 0 := hu a (by simp)
    show run δ (step δ _) u.length = _
    rw [show hd ((a :: u) ++ v) = a from rfl, step_L δ s s _ a r a (hδ a ha)]
    have := ih (a :: r) (fun x hx => hu x (by simp [hx]))
    simp only [List.cons_append, tl_cons] at this ⊢
    rw [show (u ++ v).headD 0 = hd (u ++ v) from rfl, show (u ++ v).drop 1 = tl (u ++ v) from rfl,
      this]
    simp

def size (c : Cfg S) : ℕ := c.left.length + c.right.length

theorem size_step (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (c : Cfg S) :
    size (step δ c) ≤ size c + 1 := by
  unfold step size
  rcases c with ⟨st, l, h, r⟩
  cases st with
  | none => simp
  | some s =>
    simp only
    rcases hδ : δ s h with _ | ⟨s', w, d⟩
    · simp
    · cases d <;> simp <;> omega

theorem size_run (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (c : Cfg S) (t : ℕ) :
    size (run δ c t) ≤ size c + t := by
  induction t with
  | zero => simp [run]
  | succ t ih => rw [run_succ']; have := size_step δ (run δ c t); omega

section Conv
variable [Fintype S] [DecidableEq S]

noncomputable def toCM (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (s0 : S) : CircuitMachine where
  states := Fintype.card S
  start := Fintype.equivFin S s0
  transition := fun i x =>
    (δ ((Fintype.equivFin S).symm i) x).map (fun p => (Fintype.equivFin S p.1, p.2.1, p.2.2))

noncomputable def mapCfg (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (s0 : S) (c : Cfg S) :
    MachineConfiguration (toCM δ s0) :=
  { state := (match c.st with | none => none | some s => some (Fintype.equivFin S s)),
    left := c.left, head := c.head, right := c.right }

theorem machineStep_mapCfg (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (s0 : S) (c : Cfg S) :
    machineStep (toCM δ s0) (mapCfg δ s0 c) = mapCfg δ s0 (step δ c) := by
  rcases c with ⟨st, l, h, r⟩
  cases st with
  | none => rfl
  | some s =>
    have ht : (toCM δ s0).transition (Fintype.equivFin S s) h =
        (δ s h).map (fun p => (Fintype.equivFin S p.1, p.2.1, p.2.2)) := by
      simp [toCM]
    simp only [machineStep, mapCfg]
    rw [ht]
    rcases hδ : δ s h with _ | ⟨s', w, d⟩
    · simp [step, hδ]
    · cases d <;> simp [step, hδ]

def initCfg (s0 : S) (n : ℕ) : Cfg S :=
  ⟨some s0, [], 0, List.replicate n 2⟩

theorem machineRun_eq (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (s0 : S) (n t : ℕ) :
    machineRun (toCM δ s0) n t = mapCfg δ s0 (run δ (initCfg s0 n) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ']
    show machineStep _ (machineRun (toCM δ s0) n t) = _
    rw [ih, machineStep_mapCfg]

end Conv

end AlmostLinearModComp.Composition.U.B2

noncomputable section
open Classical

namespace AlmostLinearModComp.Composition.U.B2

open AlmostLinearModComp.Composition

inductive Nx (Q : Type) where
  | goR (q : Q) | goL (q : Q) | goN
  deriving Fintype

inductive St (Q : Type) (B : ℕ) where
  | init | erase | walkRaw | walkBlk | wb (i : Fin B) | backBlk | backRaw
  | rd (q : Q) (i : Fin B) (acc : Fin B → Fin 3)
  | wl (nx : Nx Q) (code : Fin B → Fin 3) (j : Fin B)
  | mvR (q : Q) (k : Fin (B + 1)) | mvL (q : Q) (k : Fin B) | nr
  | cr (i : Fin B) (acc : Fin B → Fin 3) | sg (b : Bool) | se (b : Bool) | bd | bw | fin
  deriving Fintype

variable {Γ : Type} [Fintype Γ]

abbrev BB (Γ : Type) [Fintype Γ] : ℕ := Fintype.card (Option Γ)

def enc (t : Option Γ) : Fin (BB Γ) → Fin 3 :=
  fun j => if j = Fintype.equivFin (Option Γ) t then 2 else 1

def encL (t : Option Γ) : List (Fin 3) := List.ofFn (enc t)

def dec (acc : Fin (BB Γ) → Fin 3) : Option Γ :=
  if h : ∃ t, enc t = acc then Classical.choose h else none

def outBit (ι₂ : Bool ↪ Γ) (t : Option Γ) : Option Bool :=
  if h : ∃ b, t = some (ι₂ b) then some (Classical.choose h) else none

def acc0 {B : ℕ} : Fin B → Fin 3 := fun _ => 0

def delta (M : CookPvsNP.TM Γ) (ι₁ ι₂ : Bool ↪ Γ) (hB : 2 < BB Γ) :
    St M.Q (BB Γ) → Fin 3 → Option (St M.Q (BB Γ) × Fin 3 × Bool)
  | .init, x => some (.erase, x, true)
  | .erase, x => if x = 0 then some (.rd M.q₀ ⟨0, by omega⟩ acc0, 0, true)
      else some (.walkRaw, 0, true)
  | .walkRaw, x => if x = 0 then some (.walkBlk, 0, true) else some (.walkRaw, x, true)
  | .walkBlk, x => if x = 0 then
        some (.wb ⟨1, by omega⟩, enc (some (ι₁ true)) ⟨0, by omega⟩, true)
      else some (.walkBlk, x, true)
  | .wb i, _ => if h : i.val + 1 < BB Γ then
        some (.wb ⟨i.val + 1, h⟩, enc (some (ι₁ true)) i, true)
      else some (.backBlk, enc (some (ι₁ true)) i, false)
  | .backBlk, x => if x = 0 then some (.backRaw, 0, false) else some (.backBlk, x, false)
  | .backRaw, x => if x = 0 then some (.erase, 0, true) else some (.backRaw, x, false)
  | .rd q i acc, x =>
      if h : i.val + 1 < BB Γ then some (.rd q ⟨i.val + 1, h⟩ (Function.update acc i x), x, true)
      else
        if q = M.qaccept ∨ q = M.qreject then
          some (.wl .goN (enc (dec (Function.update acc i x))) ⟨BB Γ - 2, by omega⟩,
            enc (dec (Function.update acc i x)) ⟨BB Γ - 1, by omega⟩, false)
        else
          some (.wl (match (M.δ q (dec (Function.update acc i x))).2.2 with
              | .right => .goR (M.δ q (dec (Function.update acc i x))).1
              | .left => .goL (M.δ q (dec (Function.update acc i x))).1)
            (enc (M.δ q (dec (Function.update acc i x))).2.1) ⟨BB Γ - 2, by omega⟩,
            enc (M.δ q (dec (Function.update acc i x))).2.1 ⟨BB Γ - 1, by omega⟩, false)
  | .wl nx code j, _ => some (if j.val = 0 then
        (match nx with
          | .goR q => .mvR q ⟨BB Γ, by omega⟩
          | .goL q => .mvL q ⟨BB Γ - 2, by omega⟩
          | .goN => .nr)
      else .wl nx code ⟨j.val - 1, by omega⟩, code j, false)
  | .mvR q k, x => some (if k.val = 0 then .rd q ⟨0, by omega⟩ acc0
      else .mvR q ⟨k.val - 1, by omega⟩, x, true)
  | .mvL q k, x => some (if k.val = 0 then .rd q ⟨0, by omega⟩ acc0
      else .mvL q ⟨k.val - 1, by omega⟩, x, false)
  | .nr, x => some (.cr ⟨0, by omega⟩ acc0, x, true)
  | .cr i acc, x =>
      if i.val = 0 ∧ x = 0 then none else
      if h : i.val + 1 < BB Γ then some (.cr ⟨i.val + 1, h⟩ (Function.update acc i x), x, true)
      else match outBit ι₂ (dec (Function.update acc i x)) with
        | some b => some (.sg b, 0, true)
        | none => some (.fin, x, true)
  | .sg b, x => if x = 0 then some (.se b, 0, true) else some (.sg b, x, true)
  | .se b, x => if x = 0 then some (.bd, bitSymbol b, false) else some (.se b, x, true)
  | .bd, x => if x = 0 then some (.bw, 0, false) else some (.bd, x, false)
  | .bw, x => if x = 0 then some (.cr ⟨0, by omega⟩ acc0, 0, true) else some (.bw, x, false)
  | .fin, x => if x = 0 then none else some (.fin, x, true)

end AlmostLinearModComp.Composition.U.B2

noncomputable section
open Classical

namespace AlmostLinearModComp.Composition.U.B2

open AlmostLinearModComp.Composition

theorem hd_drop (X : List (Fin 3)) (i : ℕ) : hd (X.drop i) = X.getD i 0 := by
  induction X generalizing i with
  | nil => simp [hd]
  | cons a X ih => cases i with
    | zero => simp [hd]
    | succ i => simpa using ih i

theorem tl_drop (X : List (Fin 3)) (i : ℕ) : tl (X.drop i) = X.drop (i + 1) := by
  simp [tl, List.drop_drop]

theorem tl_eq_drop (X : List (Fin 3)) : tl X = X.drop 1 := rfl

theorem getD_tl (X : List (Fin 3)) (i : ℕ) : (tl X).getD i 0 = X.getD (i + 1) 0 := by
  cases X <;> simp [tl]

section Generic
variable {S : Type}

theorem countR (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (σ : ℕ → S) (k : ℕ)
    (hσ : ∀ i < k, ∀ x, δ (σ (i + 1)) x = some (σ i, x, true)) (l X : List (Fin 3)) :
    run δ ⟨some (σ k), l, hd X, tl X⟩ k =
      ⟨some (σ 0), (List.ofFn fun i : Fin k => X.getD i 0).reverse ++ l, hd (X.drop k),
        tl (X.drop k)⟩ := by
  induction k generalizing l X with
  | zero => rfl
  | succ k ih =>
    show run δ (step δ _) k = _
    rw [step_R δ _ _ _ _ _ _ (hσ k (by omega) _)]
    have := ih (fun i hi x => hσ i (by omega) x) (hd X :: l) (tl X)
    rw [show (tl X).headD 0 = hd (tl X) from rfl, show (tl X).drop 1 = tl (tl X) from rfl, this]
    simp only [List.ofFn_succ, List.reverse_cons, List.append_assoc, List.singleton_append,
      getD_tl, Fin.val_succ, Fin.val_zero]
    congr 2
    · congr 1; cases X <;> simp [hd]
    · rw [tl_eq_drop, List.drop_drop, Nat.add_comm]
    · rw [tl_eq_drop, List.drop_drop, Nat.add_comm]

theorem hd_eq_getD (Y : List (Fin 3)) : hd Y = Y.getD 0 0 := by cases Y <;> rfl

theorem countL (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (σ : ℕ → S) (k : ℕ)
    (w : ℕ → Fin 3 → Fin 3)
    (hσ : ∀ i < k, ∀ x, δ (σ (i + 1)) x = some (σ i, w i x, false)) (Y r : List (Fin 3)) :
    run δ ⟨some (σ k), tl Y, hd Y, r⟩ k =
      ⟨some (σ 0), tl (Y.drop k), hd (Y.drop k),
        (List.ofFn fun i : Fin k => w i (Y.getD (k - 1 - i) 0)) ++ r⟩ := by
  induction k generalizing Y r with
  | zero => rfl
  | succ k ih =>
    show run δ (step δ _) k = _
    rw [step_L δ _ _ _ _ _ _ (hσ k (by omega) _)]
    have := ih (fun i hi x => hσ i (by omega) x) (tl Y) (w k (hd Y) :: r)
    rw [show (tl Y).headD 0 = hd (tl Y) from rfl, show (tl Y).drop 1 = tl (tl Y) from rfl, this]
    simp only [List.ofFn_succ_last, List.append_assoc, List.singleton_append]
    congr 2
    · rw [tl_eq_drop, List.drop_drop, Nat.add_comm]
    · rw [tl_eq_drop, List.drop_drop, Nat.add_comm]
    · exact congrArg List.ofFn (funext fun i => by
        simp only [Fin.val_castSucc, getD_tl]; congr 2; omega)
    · simp [hd_eq_getD]

theorem countLW (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (σ : ℕ → S) (k : ℕ)
    (w : ℕ → Fin 3)
    (hσ : ∀ i < k, ∀ x, δ (σ (i + 1)) x = some (σ i, w i, false)) (Y r : List (Fin 3)) :
    run δ ⟨some (σ k), tl Y, hd Y, r⟩ k =
      ⟨some (σ 0), tl (Y.drop k), hd (Y.drop k), (List.ofFn fun i : Fin k => w i) ++ r⟩ :=
  countL δ σ k (fun i _ => w i) hσ Y r

theorem countLK (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (σ : ℕ → S) (k : ℕ)
    (hσ : ∀ i < k, ∀ x, δ (σ (i + 1)) x = some (σ i, x, false)) (Y r : List (Fin 3)) :
    run δ ⟨some (σ k), tl Y, hd Y, r⟩ k =
      ⟨some (σ 0), tl (Y.drop k), hd (Y.drop k),
        (List.ofFn fun i : Fin k => Y.getD i 0).reverse ++ r⟩ := by
  rw [countL δ σ k (fun _ x => x) hσ Y r]
  congr 2
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]

end Generic

end AlmostLinearModComp.Composition.U.B2

noncomputable section
open Classical

namespace AlmostLinearModComp.Composition.U.B2

open AlmostLinearModComp.Composition

variable {Γ : Type} [Fintype Γ]

theorem bb_pos : 0 < BB Γ := Fintype.card_pos

theorem enc_ne_zero (t : Option Γ) (j : Fin (BB Γ)) : enc t j ≠ 0 := by
  unfold enc; split_ifs <;> decide

theorem enc_injective : Function.Injective (enc (Γ := Γ)) := by
  intro t t' h
  have h1 := congrFun h (Fintype.equivFin (Option Γ) t)
  unfold enc at h1
  rw [if_pos rfl] at h1
  split_ifs at h1 with h2
  · exact (Fintype.equivFin _).injective h2
  · exact absurd h1 (by decide)

theorem dec_enc (t : Option Γ) : dec (enc t) = t := by
  unfold dec
  have h : ∃ t', enc t' = enc t := ⟨t, rfl⟩
  rw [dif_pos h]
  exact enc_injective (Classical.choose_spec h)

theorem dec_zero : dec (fun _ : Fin (BB Γ) => (0 : Fin 3)) = none := by
  unfold dec
  rw [dif_neg]
  rintro ⟨t, ht⟩
  exact enc_ne_zero t ⟨0, bb_pos⟩ (congrFun ht _)

theorem encL_length (t : Option Γ) : (encL t).length = BB Γ := List.length_ofFn

theorem encL_ne_zero (t : Option Γ) : ∀ x ∈ encL t, x ≠ 0 := by
  intro x hx
  unfold encL at hx
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact enc_ne_zero t i

theorem flat_ne_zero (R : List (Option Γ)) : ∀ x ∈ (R.map encL).flatten, x ≠ 0 := by
  intro x hx
  rw [List.mem_flatten] at hx
  obtain ⟨l, hl, hx⟩ := hx
  rw [List.mem_map] at hl
  obtain ⟨t, _, rfl⟩ := hl
  exact encL_ne_zero t x hx

theorem flat_rev_ne_zero (R : List (Option Γ)) :
    ∀ x ∈ (R.map fun t => (encL t).reverse).flatten, x ≠ 0 := by
  intro x hx
  rw [List.mem_flatten] at hx
  obtain ⟨l, hl, hx⟩ := hx
  rw [List.mem_map] at hl
  obtain ⟨t, _, rfl⟩ := hl
  exact encL_ne_zero t x (List.mem_reverse.mp hx)

theorem outBit_some (ι₂ : Bool ↪ Γ) (b : Bool) : outBit ι₂ (some (ι₂ b)) = some b := by
  unfold outBit
  split_ifs with h
  · have := Classical.choose_spec h
    exact congrArg some (ι₂.injective (Option.some.inj this)).symm
  · exact absurd ⟨b, rfl⟩ h

theorem outBit_none (ι₂ : Bool ↪ Γ) : outBit ι₂ (none : Option Γ) = none := by
  unfold outBit
  rw [dif_neg]
  rintro ⟨b, hb⟩
  cases hb

theorem bitSymbol_ne_zero (b : Bool) : bitSymbol b ≠ 0 := by
  cases b <;> decide

variable (M : CookPvsNP.TM Γ) (ι₁ ι₂ : Bool ↪ Γ) (hB : 2 < BB Γ)

theorem d_init (x : Fin 3) : delta M ι₁ ι₂ hB .init x = some (.erase, x, true) := by
  simp [delta]
theorem d_erase0 : delta M ι₁ ι₂ hB .erase 0 = some (.rd M.q₀ ⟨0, bb_pos⟩ acc0, 0, true) := by
  simp [delta]
theorem d_eraseNZ (x : Fin 3) (hx : x ≠ 0) :
    delta M ι₁ ι₂ hB .erase x = some (.walkRaw, 0, true) := by
  simp [delta, hx]
theorem d_walkRaw0 : delta M ι₁ ι₂ hB .walkRaw 0 = some (.walkBlk, 0, true) := by
  simp [delta]
theorem d_walkRawNZ (x : Fin 3) (hx : x ≠ 0) :
    delta M ι₁ ι₂ hB .walkRaw x = some (.walkRaw, x, true) := by
  simp [delta, hx]
theorem d_walkBlk0 : delta M ι₁ ι₂ hB .walkBlk 0 =
    some (.wb ⟨1, by omega⟩, enc (some (ι₁ true)) ⟨0, by omega⟩, true) := by
  simp [delta]
theorem d_walkBlkNZ (x : Fin 3) (hx : x ≠ 0) :
    delta M ι₁ ι₂ hB .walkBlk x = some (.walkBlk, x, true) := by
  simp [delta, hx]
theorem d_wb_lt (i : Fin (BB Γ)) (h : i.val + 1 < BB Γ) (x : Fin 3) :
    delta M ι₁ ι₂ hB (.wb i) x = some (.wb ⟨i.val + 1, h⟩, enc (some (ι₁ true)) i, true) := by
  simp only [delta, dif_pos h]
theorem d_wb_last (i : Fin (BB Γ)) (h : ¬ i.val + 1 < BB Γ) (x : Fin 3) :
    delta M ι₁ ι₂ hB (.wb i) x = some (.backBlk, enc (some (ι₁ true)) i, false) := by
  simp only [delta, dif_neg h]
theorem d_backBlk0 : delta M ι₁ ι₂ hB .backBlk 0 = some (.backRaw, 0, false) := by
  simp [delta]
theorem d_backBlkNZ (x : Fin 3) (hx : x ≠ 0) :
    delta M ι₁ ι₂ hB .backBlk x = some (.backBlk, x, false) := by
  simp [delta, hx]
theorem d_backRaw0 : delta M ι₁ ι₂ hB .backRaw 0 = some (.erase, 0, true) := by
  simp [delta]
theorem d_backRawNZ (x : Fin 3) (hx : x ≠ 0) :
    delta M ι₁ ι₂ hB .backRaw x = some (.backRaw, x, false) := by
  simp [delta, hx]
theorem d_rd_lt (q : M.Q) (i : Fin (BB Γ)) (acc : Fin (BB Γ) → Fin 3) (h : i.val + 1 < BB Γ)
    (x : Fin 3) :
    delta M ι₁ ι₂ hB (.rd q i acc) x =
      some (.rd q ⟨i.val + 1, h⟩ (Function.update acc i x), x, true) := by
  simp only [delta, dif_pos h]
theorem d_rd_halt (q : M.Q) (i : Fin (BB Γ)) (acc : Fin (BB Γ) → Fin 3) (h : ¬ i.val + 1 < BB Γ)
    (hq : q = M.qaccept ∨ q = M.qreject) (x : Fin 3) :
    delta M ι₁ ι₂ hB (.rd q i acc) x =
      some (.wl .goN (enc (dec (Function.update acc i x))) ⟨BB Γ - 2, by omega⟩,
            enc (dec (Function.update acc i x)) ⟨BB Γ - 1, by omega⟩, false) := by
  simp only [delta, dif_neg h, if_pos hq]
theorem d_rd_simR (q : M.Q) (i : Fin (BB Γ)) (acc : Fin (BB Γ) → Fin 3) (h : ¬ i.val + 1 < BB Γ)
    (hq : ¬ (q = M.qaccept ∨ q = M.qreject)) (x : Fin 3) (q' : M.Q) (s' : Option Γ)
    (hδ : M.δ q (dec (Function.update acc i x)) = (q', s', CookPvsNP.Move.right)) :
    delta M ι₁ ι₂ hB (.rd q i acc) x =
      some (.wl (.goR q') (enc s') ⟨BB Γ - 2, by omega⟩, enc s' ⟨BB Γ - 1, by omega⟩, false) := by
  simp only [delta, dif_neg h, if_neg hq, hδ]
theorem d_rd_simL (q : M.Q) (i : Fin (BB Γ)) (acc : Fin (BB Γ) → Fin 3) (h : ¬ i.val + 1 < BB Γ)
    (hq : ¬ (q = M.qaccept ∨ q = M.qreject)) (x : Fin 3) (q' : M.Q) (s' : Option Γ)
    (hδ : M.δ q (dec (Function.update acc i x)) = (q', s', CookPvsNP.Move.left)) :
    delta M ι₁ ι₂ hB (.rd q i acc) x =
      some (.wl (.goL q') (enc s') ⟨BB Γ - 2, by omega⟩, enc s' ⟨BB Γ - 1, by omega⟩, false) := by
  simp only [delta, dif_neg h, if_neg hq, hδ]

include hB in

def nextOf : Nx M.Q → St M.Q (BB Γ)
  | .goR q => .mvR q ⟨BB Γ, by omega⟩
  | .goL q => .mvL q ⟨BB Γ - 2, by omega⟩
  | .goN => .nr

theorem d_wl (nx : Nx M.Q) (code : Fin (BB Γ) → Fin 3) (j : Fin (BB Γ)) (x : Fin 3) :
    delta M ι₁ ι₂ hB (.wl nx code j) x =
      some (if j.val = 0 then nextOf M hB nx else .wl nx code ⟨j.val - 1, by omega⟩,
        code j, false) := by
  cases nx <;> simp [delta, nextOf]
theorem d_mvR (q : M.Q) (k : Fin (BB Γ + 1)) (x : Fin 3) :
    delta M ι₁ ι₂ hB (.mvR q k) x =
      some (if k.val = 0 then .rd q ⟨0, by omega⟩ acc0 else .mvR q ⟨k.val - 1, by omega⟩,
        x, true) := by
  simp [delta]
theorem d_mvL (q : M.Q) (k : Fin (BB Γ)) (x : Fin 3) :
    delta M ι₁ ι₂ hB (.mvL q k) x =
      some (if k.val = 0 then .rd q ⟨0, by omega⟩ acc0 else .mvL q ⟨k.val - 1, by omega⟩,
        x, false) := by
  simp [delta]
theorem d_nr (x : Fin 3) : delta M ι₁ ι₂ hB .nr x = some (.cr ⟨0, by omega⟩ acc0, x, true) := by
  simp [delta]
theorem d_cr_halt (acc : Fin (BB Γ) → Fin 3) :
    delta M ι₁ ι₂ hB (.cr ⟨0, by omega⟩ acc) 0 = none := by
  simp [delta]
theorem d_cr_lt (i : Fin (BB Γ)) (acc : Fin (BB Γ) → Fin 3) (h : i.val + 1 < BB Γ) (x : Fin 3)
    (hx : ¬ (i.val = 0 ∧ x = 0)) :
    delta M ι₁ ι₂ hB (.cr i acc) x =
      some (.cr ⟨i.val + 1, h⟩ (Function.update acc i x), x, true) := by
  simp only [delta, if_neg hx, dif_pos h]
theorem d_cr_out (i : Fin (BB Γ)) (acc : Fin (BB Γ) → Fin 3) (h : ¬ i.val + 1 < BB Γ) (x : Fin 3)
    (hx : ¬ (i.val = 0 ∧ x = 0)) (b : Bool)
    (hb : outBit ι₂ (dec (Function.update acc i x)) = some b) :
    delta M ι₁ ι₂ hB (.cr i acc) x = some (.sg b, 0, true) := by
  simp only [delta, if_neg hx, dif_neg h, hb]
theorem d_cr_end (i : Fin (BB Γ)) (acc : Fin (BB Γ) → Fin 3) (h : ¬ i.val + 1 < BB Γ) (x : Fin 3)
    (hx : ¬ (i.val = 0 ∧ x = 0))
    (hb : outBit ι₂ (dec (Function.update acc i x)) = none) :
    delta M ι₁ ι₂ hB (.cr i acc) x = some (.fin, x, true) := by
  simp only [delta, if_neg hx, dif_neg h, hb]
theorem d_sg0 (b : Bool) : delta M ι₁ ι₂ hB (.sg b) 0 = some (.se b, 0, true) := by simp [delta]
theorem d_sgNZ (b : Bool) (x : Fin 3) (hx : x ≠ 0) :
    delta M ι₁ ι₂ hB (.sg b) x = some (.sg b, x, true) := by simp [delta, hx]
theorem d_se0 (b : Bool) : delta M ι₁ ι₂ hB (.se b) 0 = some (.bd, bitSymbol b, false) := by
  simp [delta]
theorem d_seNZ (b : Bool) (x : Fin 3) (hx : x ≠ 0) :
    delta M ι₁ ι₂ hB (.se b) x = some (.se b, x, true) := by simp [delta, hx]
theorem d_bd0 : delta M ι₁ ι₂ hB .bd 0 = some (.bw, 0, false) := by simp [delta]
theorem d_bdNZ (x : Fin 3) (hx : x ≠ 0) :
    delta M ι₁ ι₂ hB .bd x = some (.bd, x, false) := by simp [delta, hx]
theorem d_bw0 : delta M ι₁ ι₂ hB .bw 0 = some (.cr ⟨0, by omega⟩ acc0, 0, true) := by
  simp [delta]
theorem d_bwNZ (x : Fin 3) (hx : x ≠ 0) :
    delta M ι₁ ι₂ hB .bw x = some (.bw, x, false) := by simp [delta, hx]
theorem d_fin0 : delta M ι₁ ι₂ hB .fin 0 = none := by simp [delta]
theorem d_finNZ (x : Fin 3) (hx : x ≠ 0) :
    delta M ι₁ ι₂ hB .fin x = some (.fin, x, true) := by simp [delta, hx]

end AlmostLinearModComp.Composition.U.B2

noncomputable section
open Classical

namespace AlmostLinearModComp.Composition.U.B2

open AlmostLinearModComp.Composition

variable {Γ : Type} [Fintype Γ] (M : CookPvsNP.TM Γ) (ι₁ ι₂ : Bool ↪ Γ) (hB : 2 < BB Γ)

def accOf (X : List (Fin 3)) (i : ℕ) : Fin (BB Γ) → Fin 3 :=
  fun j => if j.val < i then X.getD j 0 else 0

theorem accOf_zero (X : List (Fin 3)) : accOf (Γ := Γ) X 0 = acc0 := by
  funext j; simp [accOf, acc0]

theorem accOf_succ (X : List (Fin 3)) (i : ℕ) (hi : i < BB Γ) :
    Function.update (accOf (Γ := Γ) X i) ⟨i, hi⟩ (hd (X.drop i)) = accOf X (i + 1) := by
  funext j
  by_cases hj : j = ⟨i, hi⟩
  · subst hj; simp [accOf, hd_drop]
  · rw [Function.update_of_ne hj]
    have : j.val ≠ i := fun h => hj (Fin.ext h)
    simp only [accOf]
    by_cases h1 : j.val < i
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

theorem ofFn_succ_rev (X : List (Fin 3)) (i : ℕ) (Lft : List (Fin 3)) :
    hd (X.drop i) :: ((List.ofFn fun j : Fin i => X.getD j 0).reverse ++ Lft) =
      (List.ofFn fun j : Fin (i + 1) => X.getD j 0).reverse ++ Lft := by
  rw [List.ofFn_succ_last]
  simp [hd_drop]

theorem rd_run (q : M.Q) (X Lft : List (Fin 3)) : ∀ (i : ℕ) (hi : i < BB Γ),
    run (delta M ι₁ ι₂ hB) ⟨some (.rd q ⟨0, bb_pos⟩ acc0), Lft, hd X, tl X⟩ i =
      ⟨some (.rd q ⟨i, hi⟩ (accOf X i)), (List.ofFn fun j : Fin i => X.getD j 0).reverse ++ Lft,
        hd (X.drop i), tl (X.drop i)⟩
  | 0, _ => by simp [run, accOf_zero]
  | i + 1, hi => by
    rw [run_succ', rd_run q X Lft i (by omega)]
    rw [step_R _ _ _ _ _ _ _ (d_rd_lt M ι₁ ι₂ hB q ⟨i, by omega⟩ (accOf X i) hi _)]
    rw [accOf_succ X i (by omega), ofFn_succ_rev]
    rw [show (tl (X.drop i)).headD 0 = hd (tl (X.drop i)) from rfl,
      show (tl (X.drop i)).drop 1 = tl (tl (X.drop i)) from rfl, tl_drop]

theorem cr_run (X Lft : List (Fin 3)) (hX : X.getD 0 0 ≠ 0) : ∀ (i : ℕ) (hi : i < BB Γ),
    run (delta M ι₁ ι₂ hB) ⟨some (.cr ⟨0, bb_pos⟩ acc0), Lft, hd X, tl X⟩ i =
      ⟨some (.cr ⟨i, hi⟩ (accOf X i)), (List.ofFn fun j : Fin i => X.getD j 0).reverse ++ Lft,
        hd (X.drop i), tl (X.drop i)⟩
  | 0, _ => by simp [run, accOf_zero]
  | i + 1, hi => by
    rw [run_succ', cr_run X Lft hX i (by omega)]
    have hx : ¬ ((⟨i, by omega⟩ : Fin (BB Γ)).val = 0 ∧ hd (X.drop i) = 0) := by
      rintro ⟨h1, h2⟩
      simp only at h1; subst h1
      exact hX (by rw [← hd_eq_getD]; simpa using h2)
    rw [step_R _ _ _ _ _ _ _ (d_cr_lt M ι₁ ι₂ hB ⟨i, by omega⟩ (accOf X i) hi _ hx)]
    rw [accOf_succ X i (by omega), ofFn_succ_rev]
    rw [show (tl (X.drop i)).headD 0 = hd (tl (X.drop i)) from rfl,
      show (tl (X.drop i)).drop 1 = tl (tl (X.drop i)) from rfl, tl_drop]

def accFull (X : List (Fin 3)) : Fin (BB Γ) → Fin 3 := fun j => X.getD j 0

theorem accOf_last (X : List (Fin 3)) :
    Function.update (accOf (Γ := Γ) X (BB Γ - 1)) ⟨BB Γ - 1, by have := bb_pos (Γ := Γ); omega⟩
      (hd (X.drop (BB Γ - 1))) = accFull X := by
  rw [accOf_succ]
  funext j; simp only [accOf, accFull]
  rw [if_pos (by have := j.isLt; omega)]

def σW (nx : Nx M.Q) (code : Fin (BB Γ) → Fin 3) (i : ℕ) : St M.Q (BB Γ) :=
  if i = 0 then nextOf M hB nx else if h : i - 1 < BB Γ then .wl nx code ⟨i - 1, h⟩ else .init

def wOf (code : Fin (BB Γ) → Fin 3) (i : ℕ) : Fin 3 :=
  if h : i < BB Γ then code ⟨i, h⟩ else 0

theorem σW_step (nx : Nx M.Q) (code : Fin (BB Γ) → Fin 3) :
    ∀ i < BB Γ - 1, ∀ x, delta M ι₁ ι₂ hB (σW M hB nx code (i + 1)) x =
      some (σW M hB nx code i, wOf code i, false) := by
  intro i hi x
  have h1 : σW M hB nx code (i + 1) = .wl nx code ⟨i, by omega⟩ := by
    unfold σW; rw [if_neg (by omega), dif_pos (by omega)]
    all_goals simp only [Nat.add_sub_cancel]
  rw [h1, d_wl]
  have e1 : σW M hB nx code i =
      (if i = 0 then nextOf M hB nx else .wl nx code ⟨i - 1, by omega⟩) := by
    unfold σW; split_ifs <;> first | rfl | omega
  have e2 : wOf code i = code ⟨i, by omega⟩ := by unfold wOf; rw [dif_pos (by omega)]
  rw [e1, e2]

theorem rd_write (q : M.Q) (X Lft : List (Fin 3)) (code : Fin (BB Γ) → Fin 3) (nx : Nx M.Q)
    (hdec : delta M ι₁ ι₂ hB (.rd q ⟨BB Γ - 1, by omega⟩ (accOf X (BB Γ - 1)))
      (hd (X.drop (BB Γ - 1))) =
        some (.wl nx code ⟨BB Γ - 2, by omega⟩, code ⟨BB Γ - 1, by omega⟩, false)) :
    run (delta M ι₁ ι₂ hB) ⟨some (.rd q ⟨0, bb_pos⟩ acc0), Lft, hd X, tl X⟩ (2 * BB Γ - 1) =
      ⟨some (nextOf M hB nx), tl Lft, hd Lft, List.ofFn code ++ X.drop (BB Γ)⟩ := by
  have e : 2 * BB Γ - 1 = (BB Γ - 1) + 1 + (BB Γ - 1) := by omega
  rw [e, run_add, run_add, rd_run M ι₁ ι₂ hB q X Lft (BB Γ - 1) (by omega), run_one,
    step_L _ _ _ _ _ _ _ hdec]
  set Y := (List.ofFn fun j : Fin (BB Γ - 1) => X.getD j 0).reverse ++ Lft with hY
  have hσ := σW_step M ι₁ ι₂ hB nx code
  have h1 : (St.wl nx code ⟨BB Γ - 2, by omega⟩ : St M.Q (BB Γ)) = σW M hB nx code (BB Γ - 1) := by
    simp only [σW]; rw [if_neg (by omega), dif_pos (by omega)]
    all_goals (congr 2 <;> omega)
  rw [h1, show Y.drop 1 = tl Y from rfl, show Y.headD 0 = hd Y from rfl,
    countLW (delta M ι₁ ι₂ hB) (σW M hB nx code) (BB Γ - 1) (wOf code) hσ Y]
  have hYd : Y.drop (BB Γ - 1) = Lft := by
    rw [hY]; exact List.drop_left' (by simp)
  rw [hYd]
  simp only [σW, if_pos]
  congr 1
  rw [show tl (X.drop (BB Γ - 1)) = X.drop (BB Γ) by rw [tl_drop]; congr 1; omega]
  rw [List.append_cons]
  congr 1
  apply List.ext_getElem (by simp <;> omega)
  intro j h1 h2
  rw [List.getElem_ofFn]
  by_cases hj : j < BB Γ - 1
  · rw [List.getElem_append_left (by simpa using hj)]
    rw [List.getElem_ofFn]; unfold wOf; rw [dif_pos (show j < BB Γ by omega)]
  · have : j = BB Γ - 1 := by simp only [List.length_append, List.length_ofFn, List.length_singleton, List.length_cons, List.length_nil] at h1 h2; omega
    subst this
    rw [List.getElem_append_right (by simp)]
    simp

end AlmostLinearModComp.Composition.U.B2

noncomputable section
open Classical

namespace AlmostLinearModComp.Composition.U.B2

open AlmostLinearModComp.Composition

variable {Γ : Type} [Fintype Γ] (M : CookPvsNP.TM Γ) (ι₁ ι₂ : Bool ↪ Γ) (hB : 2 < BB Γ)

def flatL (L : List (Option Γ)) : List (Fin 3) := (L.map fun t => (encL t).reverse).flatten
def flatR (R : List (Option Γ)) : List (Fin 3) := (R.map encL).flatten

@[simp] theorem flatL_nil : flatL ([] : List (Option Γ)) = [] := rfl
@[simp] theorem flatL_cons (a : Option Γ) (L : List (Option Γ)) :
    flatL (a :: L) = (encL a).reverse ++ flatL L := by simp [flatL]
@[simp] theorem flatR_nil : flatR ([] : List (Option Γ)) = [] := rfl
@[simp] theorem flatR_cons (a : Option Γ) (L : List (Option Γ)) :
    flatR (a :: L) = encL a ++ flatR L := by simp [flatR]

theorem flatR_length (R : List (Option Γ)) : (flatR R).length = BB Γ * R.length := by
  induction R with
  | nil => simp
  | cons a R ih => simp [ih, encL_length]; ring

def HB (s : Option Γ) (P : List (Fin 3)) (R : List (Option Γ)) : Prop :=
  P = encL s ∨ (s = none ∧ (P = List.replicate (BB Γ) 0 ∨ (P = [] ∧ R = [])))

def REL (c : CookPvsNP.Cfg Γ M.Q) (o : Cfg (St M.Q (BB Γ))) : Prop :=
  o.st = some (.rd c.state ⟨0, bb_pos⟩ acc0) ∧ ∃ Z P, (∀ z ∈ Z, z = 0) ∧
    o.left = flatL c.left ++ Z ∧ o.head = hd (P ++ flatR c.right) ∧
    o.right = tl (P ++ flatR c.right) ∧ HB c.head P c.right

theorem HB_dec (s : Option Γ) (P : List (Fin 3)) (R : List (Option Γ)) (h : HB s P R) :
    dec (accFull (Γ := Γ) (P ++ flatR R)) = s := by
  rcases h with rfl | ⟨rfl, h | ⟨rfl, rfl⟩⟩
  · have : accFull (Γ := Γ) (encL s ++ flatR R) = enc s := by
      funext j
      simp only [accFull, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [encL_length]; exact j.isLt),
        List.getElem?_eq_getElem (by rw [encL_length]; exact j.isLt), Option.getD_some]
      simp only [encL, List.getElem_ofFn]
    rw [this, dec_enc]
  · subst h
    have : accFull (Γ := Γ) (List.replicate (BB Γ) 0 ++ flatR R) = fun _ => 0 := by
      funext j
      simp only [accFull, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [List.length_replicate]; exact j.isLt)]
      simp
    rw [this, dec_zero]
  · have : accFull (Γ := Γ) ([] ++ flatR ([] : List (Option Γ))) = fun _ => 0 := by
      funext j; simp [accFull]
    rw [this, dec_zero]

theorem HB_drop (s : Option Γ) (P : List (Fin 3)) (R : List (Option Γ)) (h : HB s P R) :
    (P ++ flatR R).drop (BB Γ) = flatR R := by
  rcases h with rfl | ⟨rfl, h | ⟨rfl, rfl⟩⟩
  · exact List.drop_left' (encL_length s)
  · subst h; exact List.drop_left' (by simp)
  · simp

theorem zeros_headtail (F Z : List (Fin 3)) (hZ : ∀ z ∈ Z, z = 0) :
    ∃ Z', (∀ z ∈ Z', z = 0) ∧ hd (F ++ Z) :: tl (F ++ Z) = F ++ Z' := by
  cases F with
  | cons a F => exact ⟨Z, hZ, rfl⟩
  | nil =>
    cases Z with
    | nil => exact ⟨[0], by simp, rfl⟩
    | cons z Z => exact ⟨z :: Z, hZ, rfl⟩

theorem rev_ofFn_getD (E T : List (Fin 3)) (k : ℕ) (hk : k ≤ E.length) :
    (List.ofFn fun i : Fin k => (E.reverse ++ T).getD i 0).reverse = E.drop (E.length - k) := by
  apply List.ext_getElem (by simp <;> omega)
  intro j h1 h2
  simp only [List.length_reverse, List.length_ofFn] at h1
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_drop]
  simp only [List.length_ofFn, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp <;> omega), List.getElem?_reverse (by omega)]
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  congr 1; omega

end AlmostLinearModComp.Composition.U.B2

noncomputable section
open Classical

namespace AlmostLinearModComp.Composition.U.B2

open AlmostLinearModComp.Composition

variable {Γ : Type} [Fintype Γ] (M : CookPvsNP.TM Γ) (ι₁ ι₂ : Bool ↪ Γ) (hB : 2 < BB Γ)

def σR (q : M.Q) (i : ℕ) : St M.Q (BB Γ) :=
  if i = 0 then .rd q ⟨0, bb_pos⟩ acc0 else if h : i - 1 < BB Γ + 1 then .mvR q ⟨i - 1, h⟩ else .init
def σL (q : M.Q) (i : ℕ) : St M.Q (BB Γ) :=
  if i = 0 then .rd q ⟨0, bb_pos⟩ acc0 else if h : i - 1 < BB Γ then .mvL q ⟨i - 1, h⟩ else .init

theorem σR_step (q : M.Q) : ∀ i < BB Γ + 1, ∀ x,
    delta M ι₁ ι₂ hB (σR M q (i + 1)) x = some (σR M q i, x, true) := by
  intro i hi x
  have h1 : σR M q (i + 1) = .mvR q ⟨i, hi⟩ := by
    unfold σR; rw [if_neg (by omega), dif_pos (by omega)]
    all_goals simp only [Nat.add_sub_cancel]
  rw [h1, d_mvR]
  have e1 : σR M q i = (if i = 0 then .rd q ⟨0, bb_pos⟩ acc0 else .mvR q ⟨i - 1, by omega⟩) := by
    unfold σR; split_ifs <;> first | rfl | omega
  rw [e1]

theorem σL_step (q : M.Q) : ∀ i < BB Γ, ∀ x,
    delta M ι₁ ι₂ hB (σL M q (i + 1)) x = some (σL M q i, x, false) := by
  intro i hi x
  have h1 : σL M q (i + 1) = .mvL q ⟨i, hi⟩ := by
    unfold σL; rw [if_neg (by omega), dif_pos (by omega)]
    all_goals simp only [Nat.add_sub_cancel]
  rw [h1, d_mvL]
  have e1 : σL M q i = (if i = 0 then .rd q ⟨0, bb_pos⟩ acc0 else .mvL q ⟨i - 1, by omega⟩) := by
    unfold σL; split_ifs <;> first | rfl | omega
  rw [e1]

theorem ofFn_getD_prefix (E T : List (Fin 3)) (k : ℕ) (hk : E.length = k) :
    (List.ofFn fun i : Fin k => (E ++ T).getD i 0) = E := by
  subst hk
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left h2, List.getElem?_eq_getElem h2, Option.getD_some]

theorem hd_append_ne (E T : List (Fin 3)) (h : E ≠ []) : hd (E ++ T) = hd E := by
  cases E with
  | nil => exact absurd rfl h
  | cons a E => rfl

theorem tl_append_ne (E T : List (Fin 3)) (h : E ≠ []) : tl (E ++ T) = tl E ++ T := by
  cases E with
  | nil => exact absurd rfl h
  | cons a E => rfl

theorem encL_ne_nil (a : Option Γ) : encL a ≠ [] := by
  intro h; have h1 := encL_length a; rw [h, List.length_nil] at h1; have := bb_pos (Γ := Γ); omega

theorem getD_rev_last (E T : List (Fin 3)) (k : ℕ) (hk : E.length = k + 1) :
    (E.reverse ++ T).getD k 0 = hd E := by
  cases E with
  | nil => simp at hk
  | cons e E =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hk
    subst hk
    rw [List.reverse_cons, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)]
    simp

theorem zeros_getD (Z : List (Fin 3)) (hZ : ∀ z ∈ Z, z = 0) (i : ℕ) : Z.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases h' : Z[i]? with
  | none => rfl
  | some v => exact hZ v (List.mem_of_getElem? h')

theorem sim_step (c : CookPvsNP.Cfg Γ M.Q) (o : Cfg (St M.Q (BB Γ))) (h : REL M c o)
    (hnh : ¬ M.IsHalting c) :
    ∃ t ≤ 3 * BB Γ, REL M (M.step c) (run (delta M ι₁ ι₂ hB) o t) := by
  obtain ⟨hst, Z, P, hZ, hl, hh, hr, hHB⟩ := h
  rcases o with ⟨st, Lft, oh, orr⟩
  simp only at hst hl hh hr
  subst hst hh hr hl
  have hdecX : dec (Function.update (accOf (Γ := Γ) (P ++ flatR c.right) (BB Γ - 1))
      ⟨BB Γ - 1, by omega⟩ (hd ((P ++ flatR c.right).drop (BB Γ - 1)))) = c.head := by
    rw [accOf_last hB, HB_dec _ _ _ hHB]
  have hdrop : (P ++ flatR c.right).drop (BB Γ) = flatR c.right := HB_drop _ _ _ hHB
  have hnh' : ¬ (c.state = M.qaccept ∨ c.state = M.qreject) := hnh
  rcases hδ : M.δ c.state c.head with ⟨q', s', mv⟩
  have hδ' : M.δ c.state (dec (Function.update (accOf (Γ := Γ) (P ++ flatR c.right) (BB Γ - 1))
      ⟨BB Γ - 1, by omega⟩ (hd ((P ++ flatR c.right).drop (BB Γ - 1))))) = (q', s', mv) := by
    rw [hdecX, hδ]
  cases mv with
  | right =>
    have hdec := d_rd_simR M ι₁ ι₂ hB c.state ⟨BB Γ - 1, by omega⟩
      (accOf (P ++ flatR c.right) (BB Γ - 1))
      (by show ¬ (BB Γ - 1 + 1 < BB Γ); omega) hnh' _ q' s' hδ'
    have hw := rd_write M ι₁ ι₂ hB c.state (P ++ flatR c.right) (flatL c.left ++ Z)
      (enc s') (.goR q') hdec
    have hc := countR (delta M ι₁ ι₂ hB) (σR M q') (BB Γ + 1) (σR_step M ι₁ ι₂ hB q')
      (tl (flatL c.left ++ Z)) (hd (flatL c.left ++ Z) :: (encL s' ++ flatR c.right))
    rw [hd_cons, tl_cons] at hc
    refine ⟨(2 * BB Γ - 1) + (BB Γ + 1), by omega, ?_⟩
    rw [run_add, hw, hdrop]
    have hn : nextOf M hB (.goR q') = σR M q' (BB Γ + 1) := by
      unfold nextOf σR; rw [if_neg (by omega), dif_pos (by omega)]
      all_goals simp only [Nat.add_sub_cancel]
    rw [hn, show List.ofFn (enc s') = encL s' from rfl, hc]
    have hstep : M.step c = (⟨q', s' :: c.left, c.right.headD none, c.right.tail⟩ : CookPvsNP.Cfg Γ M.Q) := by
      simp only [CookPvsNP.TM.step, if_neg hnh, hδ]
    rw [hstep]
    obtain ⟨Z', hZ', hZe⟩ := zeros_headtail (flatL c.left) Z hZ
    have hof : (List.ofFn fun i : Fin (BB Γ + 1) =>
        (hd (flatL c.left ++ Z) :: (encL s' ++ flatR c.right)).getD i 0) =
          hd (flatL c.left ++ Z) :: encL s' := by
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
      rw [ofFn_getD_prefix _ _ _ (encL_length s')]
    have hdr : (hd (flatL c.left ++ Z) :: (encL s' ++ flatR c.right)).drop (BB Γ + 1) =
        flatR c.right := by
      simp only [List.drop_succ_cons]; exact List.drop_left' (encL_length s')
    rw [hof, hdr]
    have hleft : (hd (flatL c.left ++ Z) :: encL s').reverse ++ tl (flatL c.left ++ Z) =
        flatL (s' :: c.left) ++ Z' := by
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, flatL_cons]
      rw [hZe]
    simp only [REL]
    rw [hleft]
    cases hR : c.right with
    | nil =>
      refine ⟨by simp [σR], Z', [], hZ', rfl, by simp, by simp, ?_⟩
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    | cons a R' =>
      exact ⟨by simp [σR], Z', encL a, hZ', rfl, by simp, by simp, Or.inl rfl⟩
  | left =>
    have hdec := d_rd_simL M ι₁ ι₂ hB c.state ⟨BB Γ - 1, by omega⟩
      (accOf (P ++ flatR c.right) (BB Γ - 1))
      (by show ¬ (BB Γ - 1 + 1 < BB Γ); omega) hnh' _ q' s' hδ'
    have hw := rd_write M ι₁ ι₂ hB c.state (P ++ flatR c.right) (flatL c.left ++ Z)
      (enc s') (.goL q') hdec
    have hc := countLK (delta M ι₁ ι₂ hB) (σL M q') (BB Γ - 1)
      (fun i hi x => σL_step M ι₁ ι₂ hB q' i (by omega) x) (flatL c.left ++ Z)
      (encL s' ++ flatR c.right)
    refine ⟨(2 * BB Γ - 1) + (BB Γ - 1), by omega, ?_⟩
    rw [run_add, hw, hdrop]
    have hn : nextOf M hB (.goL q') = σL M q' (BB Γ - 1) := by
      simp only [nextOf, σL]; rw [if_neg (by omega), dif_pos (by omega)]
      all_goals (congr 2 <;> omega)
    rw [hn, show List.ofFn (enc s') = encL s' from rfl, hc]
    cases hL : c.left with
    | nil =>
      have hstep : M.step c = (⟨q', [], none, s' :: c.right⟩ : CookPvsNP.Cfg Γ M.Q) := by
        simp only [CookPvsNP.TM.step, if_neg hnh, hδ, hL]
      rw [hstep]
      simp only [REL, flatL_nil, List.nil_append]
      have hz := zeros_getD Z hZ
      refine ⟨by simp [σL], tl (Z.drop (BB Γ - 1)), List.replicate (BB Γ) 0, ?_, rfl, ?_, ?_,
        Or.inr ⟨rfl, Or.inl rfl⟩⟩
      · intro z hz'
        rw [tl_eq_drop, List.drop_drop] at hz'
        exact hZ z (List.mem_of_mem_drop hz')
      · rw [hd_drop, hz]
        obtain ⟨b, hb⟩ : ∃ b, BB Γ = b + 1 := ⟨BB Γ - 1, by omega⟩
        rw [hb]; rfl
      · simp only [hz, List.ofFn_const, List.reverse_replicate, flatR_cons]
        obtain ⟨b, hb⟩ : ∃ b, BB Γ = b + 1 := ⟨BB Γ - 1, by omega⟩
        rw [hb, List.replicate_succ]
        simp [tl]
    | cons a L' =>
      have hstep : M.step c = (⟨q', L', a, s' :: c.right⟩ : CookPvsNP.Cfg Γ M.Q) := by
        simp only [CookPvsNP.TM.step, if_neg hnh, hδ, hL]
      rw [hstep]
      simp only [REL, flatL_cons, List.append_assoc]
      have hrev := rev_ofFn_getD (encL a) (flatL L' ++ Z) (BB Γ - 1)
        (by rw [encL_length]; omega)
      rw [encL_length, show BB Γ - (BB Γ - 1) = 1 by omega] at hrev
      have hdrop2 : ((encL a).reverse ++ (flatL L' ++ Z)).drop (BB Γ) = flatL L' ++ Z :=
        List.drop_left' (by simp [encL_length])
      refine ⟨by simp [σL], Z, encL a, hZ, ?_, ?_, ?_, Or.inl rfl⟩
      · rw [tl_drop, show BB Γ - 1 + 1 = BB Γ by omega, hdrop2]
      · rw [hd_drop, getD_rev_last _ _ _ (by rw [encL_length]; omega),
          hd_append_ne _ _ (encL_ne_nil a)]
      · rw [hrev, tl_append_ne _ _ (encL_ne_nil a), flatR_cons]
        rfl

theorem norm_phase (c : CookPvsNP.Cfg Γ M.Q) (o : Cfg (St M.Q (BB Γ))) (h : REL M c o)
    (hh : M.IsHalting c) :
    ∃ L', run (delta M ι₁ ι₂ hB) o (2 * BB Γ) =
      ⟨some (.cr ⟨0, bb_pos⟩ acc0), L', hd (flatR (c.head :: c.right)),
        tl (flatR (c.head :: c.right))⟩ := by
  obtain ⟨hst, Z, P, hZ, hl, hh', hr, hHB⟩ := h
  rcases o with ⟨st, Lft, oh, orr⟩
  simp only at hst hl hh' hr
  subst hst hh' hr
  have hdecX : dec (Function.update (accOf (Γ := Γ) (P ++ flatR c.right) (BB Γ - 1))
      ⟨BB Γ - 1, by omega⟩ (hd ((P ++ flatR c.right).drop (BB Γ - 1)))) = c.head := by
    rw [accOf_last hB, HB_dec _ _ _ hHB]
  have hdrop : (P ++ flatR c.right).drop (BB Γ) = flatR c.right := HB_drop _ _ _ hHB
  have hdec := d_rd_halt M ι₁ ι₂ hB c.state ⟨BB Γ - 1, by omega⟩
      (accOf (P ++ flatR c.right) (BB Γ - 1))
      (by show ¬ (BB Γ - 1 + 1 < BB Γ); omega) hh (hd ((P ++ flatR c.right).drop (BB Γ - 1)))
  rw [hdecX] at hdec
  have hw := rd_write M ι₁ ι₂ hB c.state (P ++ flatR c.right) Lft (enc c.head) .goN hdec
  refine ⟨hd Lft :: tl Lft, ?_⟩
  rw [show 2 * BB Γ = (2 * BB Γ - 1) + 1 by omega, run_add, hw, hdrop, run_one]
  rw [show nextOf M hB .goN = .nr from rfl, step_R _ _ _ _ _ _ _ (d_nr M ι₁ ι₂ hB _)]
  rfl

end AlmostLinearModComp.Composition.U.B2

noncomputable section
open Classical

namespace AlmostLinearModComp.Composition.U.B2

open AlmostLinearModComp.Composition

variable {Γ : Type} [Fintype Γ] (M : CookPvsNP.TM Γ) (ι₁ ι₂ : Bool ↪ Γ) (hB : 2 < BB Γ)

theorem walkR_nil' {S : Type} (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (s : S)
    (hδ : ∀ x : Fin 3, x ≠ 0 → δ s x = some (s, x, true))
    (u l : List (Fin 3)) (hu : ∀ x ∈ u, x ≠ 0) :
    run δ ⟨some s, l, hd u, tl u⟩ u.length = ⟨some s, u.reverse ++ l, 0, []⟩ := by
  simpa using walkR δ s hδ u [] l hu

theorem flatR_ne_zero (R : List (Option Γ)) : ∀ x ∈ flatR R, x ≠ 0 := flat_ne_zero R

theorem accFull_encL (t : Option Γ) (T : List (Fin 3)) : accFull (Γ := Γ) (encL t ++ T) = enc t := by
  funext j
  simp only [accFull, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rw [encL_length]; exact j.isLt),
    List.getElem?_eq_getElem (by rw [encL_length]; exact j.isLt), Option.getD_some]
  simp only [encL, List.getElem_ofFn]

theorem encL_getD0 (t : Option Γ) (T : List (Fin 3)) : (encL t ++ T).getD 0 0 ≠ 0 := by
  have h : 0 < (encL t).length := by rw [encL_length]; exact bb_pos
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.getElem?_eq_getElem h,
    Option.getD_some]
  simp only [encL, List.getElem_ofFn]
  exact enc_ne_zero _ _

theorem cr_block (t : Option Γ) (T Lx : List (Fin 3)) :
    run (delta M ι₁ ι₂ hB) ⟨some (.cr ⟨0, bb_pos⟩ acc0), Lx, hd (encL t ++ T), tl (encL t ++ T)⟩
      (BB Γ - 1) =
      ⟨some (.cr ⟨BB Γ - 1, by omega⟩ (accOf (encL t ++ T) (BB Γ - 1))),
        (List.ofFn fun j : Fin (BB Γ - 1) => (encL t ++ T).getD j 0).reverse ++ Lx,
        hd ((encL t ++ T).drop (BB Γ - 1)), tl ((encL t ++ T).drop (BB Γ - 1))⟩ :=
  cr_run M ι₁ ι₂ hB (encL t ++ T) Lx (encL_getD0 t T) (BB Γ - 1) (by omega)

theorem tl_drop_last (t : Option Γ) (T : List (Fin 3)) :
    tl ((encL t ++ T).drop (BB Γ - 1)) = T := by
  have := bb_pos (Γ := Γ)
  rw [tl_drop, show BB Γ - 1 + 1 = BB Γ by omega]
  exact List.drop_left' (encL_length t)

theorem copy_iter (b : Bool) (rest' : List (Option Γ)) (Lx G D : List (Fin 3))
    (hG0 : hd G = 0) (hGD : tl G = D) (hD : ∀ x ∈ D, x ≠ 0) :
    ∃ Lx', run (delta M ι₁ ι₂ hB)
      ⟨some (.cr ⟨0, bb_pos⟩ acc0), Lx, hd (flatR (some (ι₂ b) :: rest') ++ G),
        tl (flatR (some (ι₂ b) :: rest') ++ G)⟩
      (BB Γ + 4 + 2 * (flatR rest').length + 2 * D.length) =
      ⟨some (.cr ⟨0, bb_pos⟩ acc0), Lx', hd (flatR rest' ++ (0 :: (D ++ [bitSymbol b]))),
        tl (flatR rest' ++ (0 :: (D ++ [bitSymbol b])))⟩ := by
  have hF : ∀ x ∈ flatR rest', x ≠ 0 := flatR_ne_zero rest'
  rw [flatR_cons, List.append_assoc]
  generalize flatR rest' = F at hF ⊢
  have hFr : ∀ x ∈ F.reverse, x ≠ 0 := fun x hx => hF x (List.mem_reverse.mp hx)
  have hDr : ∀ x ∈ D.reverse, x ≠ 0 := fun x hx => hD x (List.mem_reverse.mp hx)
  have e : BB Γ + 4 + 2 * F.length + 2 * D.length =
      (BB Γ - 1) + (1 + (F.length + (1 + (D.length + (1 + (D.reverse.length + (1 +
        (F.reverse.length + 1)))))))) := by simp only [List.length_reverse]; omega
  rw [e]

  rw [run_add, cr_block M ι₁ ι₂ hB, run_add, run_one]
  have hout : delta M ι₁ ι₂ hB (.cr ⟨BB Γ - 1, by omega⟩
      (accOf (encL (some (ι₂ b)) ++ (F ++ G)) (BB Γ - 1)))
      (hd ((encL (some (ι₂ b)) ++ (F ++ G)).drop (BB Γ - 1))) = some (.sg b, 0, true) := by
    apply d_cr_out
    · show ¬ (BB Γ - 1 + 1 < BB Γ); omega
    · rintro ⟨h1, _⟩; simp only at h1; omega
    · rw [accOf_last hB, accFull_encL, dec_enc, outBit_some]
  rw [step_R _ _ _ _ _ _ _ hout]
  rw [show ((tl ((encL (some (ι₂ b)) ++ (F ++ G)).drop (BB Γ - 1)))).headD 0 =
      hd (tl ((encL (some (ι₂ b)) ++ (F ++ G)).drop (BB Γ - 1))) from rfl,
    show ((tl ((encL (some (ι₂ b)) ++ (F ++ G)).drop (BB Γ - 1)))).drop 1 =
      tl (tl ((encL (some (ι₂ b)) ++ (F ++ G)).drop (BB Γ - 1))) from rfl, tl_drop_last]

  rw [run_add, walkR (delta M ι₁ ι₂ hB) (.sg b) (fun x hx => d_sgNZ M ι₁ ι₂ hB b x hx) F G _ hF]
  rw [run_add, hG0, run_one, step_R _ _ _ _ _ _ _ (d_sg0 M ι₁ ι₂ hB b)]
  rw [show (tl G).headD 0 = hd (tl G) from rfl, show (tl G).drop 1 = tl (tl G) from rfl, hGD]

  rw [run_add, walkR_nil' (delta M ι₁ ι₂ hB) (.se b) (fun x hx => d_seNZ M ι₁ ι₂ hB b x hx) D _ hD,
    run_add, run_one, step_L _ _ _ _ _ _ _ (d_se0 M ι₁ ι₂ hB b)]

  rw [show ∀ Y : List (Fin 3), Y.drop 1 = tl Y from fun _ => rfl,
    show ∀ Y : List (Fin 3), Y.headD 0 = hd Y from fun _ => rfl]
  rw [run_add, walkL (delta M ι₁ ι₂ hB) .bd (fun x hx => d_bdNZ M ι₁ ι₂ hB x hx) D.reverse
    _ [bitSymbol b] hDr, hd_cons, tl_cons, run_add, run_one, step_L _ _ _ _ _ _ _ (d_bd0 M ι₁ ι₂ hB)]

  rw [show ∀ Y : List (Fin 3), Y.drop 1 = tl Y from fun _ => rfl,
    show ∀ Y : List (Fin 3), Y.headD 0 = hd Y from fun _ => rfl]
  rw [run_add, walkL (delta M ι₁ ι₂ hB) .bw (fun x hx => d_bwNZ M ι₁ ι₂ hB x hx) F.reverse
    _ _ hFr, hd_cons, tl_cons, run_one, step_R _ _ _ _ _ _ _ (d_bw0 M ι₁ ι₂ hB)]
  simp only [List.reverse_reverse]
  exact ⟨_, rfl⟩

theorem copy_halt_nil (Lx G : List (Fin 3)) (hG0 : hd G = 0) :
    run (delta M ι₁ ι₂ hB) ⟨some (.cr ⟨0, bb_pos⟩ acc0), Lx, hd (flatR ([] : List (Option Γ)) ++ G),
      tl (flatR ([] : List (Option Γ)) ++ G)⟩ 1 = ⟨none, Lx, 0, tl G⟩ := by
  rw [run_one, flatR_nil, List.nil_append, hG0, step_H _ _ _ _ _ (d_cr_halt M ι₁ ι₂ hB acc0)]

theorem copy_halt_none (rest' : List (Option Γ)) (Lx G : List (Fin 3)) (hG0 : hd G = 0) :
    ∃ Lx', run (delta M ι₁ ι₂ hB) ⟨some (.cr ⟨0, bb_pos⟩ acc0), Lx,
      hd (flatR (none :: rest') ++ G), tl (flatR (none :: rest') ++ G)⟩
      (BB Γ + (flatR rest').length + 1) = ⟨none, Lx', 0, tl G⟩ := by
  have hF : ∀ x ∈ flatR rest', x ≠ 0 := flatR_ne_zero rest'
  rw [flatR_cons, List.append_assoc]
  generalize flatR rest' = F at hF ⊢
  have e : BB Γ + F.length + 1 = (BB Γ - 1) + (1 + (F.length + 1)) := by omega
  rw [e, run_add, cr_block M ι₁ ι₂ hB, run_add, run_one]
  have hout : delta M ι₁ ι₂ hB (.cr ⟨BB Γ - 1, by omega⟩
      (accOf (encL (none : Option Γ) ++ (F ++ G)) (BB Γ - 1)))
      (hd ((encL (none : Option Γ) ++ (F ++ G)).drop (BB Γ - 1))) =
        some (.fin, hd ((encL (none : Option Γ) ++ (F ++ G)).drop (BB Γ - 1)), true) := by
    apply d_cr_end
    · show ¬ (BB Γ - 1 + 1 < BB Γ); omega
    · rintro ⟨h1, _⟩; simp only at h1; omega
    · rw [accOf_last hB, accFull_encL, dec_enc, outBit_none]
  rw [step_R _ _ _ _ _ _ _ hout]
  rw [show ∀ Y : List (Fin 3), Y.drop 1 = tl Y from fun _ => rfl,
    show ∀ Y : List (Fin 3), Y.headD 0 = hd Y from fun _ => rfl, tl_drop_last]
  rw [run_add, walkR (delta M ι₁ ι₂ hB) .fin (fun x hx => d_finNZ M ι₁ ι₂ hB x hx) F G _ hF, run_one, hG0,
    step_H _ _ _ _ _ (d_fin0 M ι₁ ι₂ hB)]
  exact ⟨_, rfl⟩

theorem flatR_append (A C : List (Option Γ)) : flatR (A ++ C) = flatR A ++ flatR C := by
  simp [flatR]

theorem copy_all (j : ℕ) : ∀ (out pre : List Bool) (Lx G : List (Fin 3)) (K : ℕ),
    hd G = 0 → tl G = pre.map bitSymbol →
    BB Γ + 4 + 2 * (flatR (out.map (some ∘ ι₂) ++ List.replicate j none)).length +
      2 * (pre.length + out.length) ≤ K →
    ∃ t ≤ (out.length + 1) * K, ∃ Lx',
      run (delta M ι₁ ι₂ hB) ⟨some (.cr ⟨0, bb_pos⟩ acc0), Lx,
        hd (flatR (out.map (some ∘ ι₂) ++ List.replicate j none) ++ G),
        tl (flatR (out.map (some ∘ ι₂) ++ List.replicate j none) ++ G)⟩ t =
      ⟨none, Lx', 0, (pre ++ out).map bitSymbol⟩
  | [], pre, Lx, G, K, hG0, hGD, hK => by
    simp only [List.map_nil, List.nil_append, List.append_nil] at hK ⊢
    cases j with
    | zero =>
      refine ⟨1, by simp only [List.length_nil, zero_add, one_mul]; omega, Lx, ?_⟩
      rw [List.replicate_zero, copy_halt_nil M ι₁ ι₂ hB Lx G hG0, hGD]
    | succ j =>
      obtain ⟨Lx', h⟩ := copy_halt_none M ι₁ ι₂ hB (List.replicate j none) Lx G hG0
      refine ⟨BB Γ + (flatR (List.replicate j none)).length + 1, ?_, Lx',
        by rw [List.replicate_succ, h, hGD]⟩
      rw [List.replicate_succ, flatR_cons, List.length_append, encL_length] at hK
      simp only [List.length_nil, zero_add, one_mul]; omega
  | b :: out, pre, Lx, G, K, hG0, hGD, hK => by
    have hD : ∀ x ∈ pre.map bitSymbol, x ≠ 0 := by
      intro x hx; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx; exact bitSymbol_ne_zero c
    obtain ⟨Lx1, h1⟩ := copy_iter M ι₁ ι₂ hB b (out.map (some ∘ ι₂) ++ List.replicate j none)
      Lx G (pre.map bitSymbol) hG0 hGD hD
    have hK' : BB Γ + 4 + 2 * (flatR (out.map (some ∘ ι₂) ++ List.replicate j none)).length +
        2 * ((pre ++ [b]).length + out.length) ≤ K := by
      simp only [List.map_cons, List.cons_append, flatR_cons, List.length_append,
        encL_length, List.length_cons, List.length_singleton, List.length_nil] at hK ⊢
      have := bb_pos (Γ := Γ); omega
    obtain ⟨t, ht, Lx', h2⟩ := copy_all j out (pre ++ [b]) Lx1 (0 :: (pre.map bitSymbol ++
      [bitSymbol b])) K rfl (by simp) hK'
    refine ⟨(BB Γ + 4 + 2 * (flatR (out.map (some ∘ ι₂) ++ List.replicate j none)).length +
      2 * (pre.map bitSymbol).length) + t, ?_, Lx', ?_⟩
    · simp only [List.map_cons, List.cons_append, flatR_cons, List.length_append,
        encL_length, List.length_cons, List.length_map] at hK ⊢
      nlinarith
    · simp only [List.map_cons, List.cons_append, Function.comp_apply] at h1 ⊢
      rw [run_add, h1, h2]
      simp

end AlmostLinearModComp.Composition.U.B2

noncomputable section
open Classical

namespace AlmostLinearModComp.Composition.U.B2

open AlmostLinearModComp.Composition

section Generic
variable {S : Type}

theorem countRW (δ : S → Fin 3 → Option (S × Fin 3 × Bool)) (σ : ℕ → S) (k : ℕ)
    (w : ℕ → Fin 3) (hσ : ∀ i < k, δ (σ (i + 1)) 0 = some (σ i, w i, true)) (l : List (Fin 3)) :
    run δ ⟨some (σ k), l, 0, []⟩ k = ⟨some (σ 0), (List.ofFn fun i : Fin k => w i) ++ l, 0, []⟩ := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have := ih (fun i hi => hσ i (by omega)) (w k :: l)
    show run δ (step δ _) k = _
    rw [step_R δ _ _ _ _ _ _ (hσ k (by omega))]
    exact this.trans (by rw [List.ofFn_succ_last]; simp)

end Generic

variable {Γ : Type} [Fintype Γ] (M : CookPvsNP.TM Γ) (ι₁ ι₂ : Bool ↪ Γ) (hB : 2 < BB Γ)

def Cj (ι : Bool ↪ Γ) (j : ℕ) : List (Fin 3) := flatR (List.replicate j (some (ι true)))

def Tj (ι : Bool ↪ Γ) : ℕ → List (Fin 3)
  | 0 => []
  | j + 1 => 0 :: Cj ι (j + 1)

theorem Tj_hd (j : ℕ) : hd (Tj ι₁ j) = 0 := by cases j <;> rfl
theorem Tj_tl (j : ℕ) : tl (Tj ι₁ j) = Cj ι₁ j := by cases j <;> rfl

theorem Cj_succ (j : ℕ) : Cj ι₁ (j + 1) = Cj ι₁ j ++ encL (some (ι₁ true)) := by
  simp [Cj, List.replicate_succ', flatR_append]

theorem Cj_length (j : ℕ) : (Cj ι₁ j).length = j * BB Γ := by
  rw [Cj, flatR_length, List.length_replicate, Nat.mul_comm]

def E1 (n j : ℕ) : Cfg (St M.Q (BB Γ)) :=
  ⟨some .erase, List.replicate (j + 1) 0, hd (List.replicate (n - j) 2 ++ Tj ι₁ j),
    tl (List.replicate (n - j) 2 ++ Tj ι₁ j)⟩

def wbσ (i : ℕ) : St M.Q (BB Γ) :=
  .wb ⟨BB Γ - 1 - i, lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt bb_pos Nat.one_pos)⟩

def wbw (c : Option Γ) (i : ℕ) : Fin 3 :=
  if h : i < BB Γ - 2 then enc c ⟨BB Γ - 2 - i,
    lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt bb_pos Nat.two_pos)⟩ else 0

include hB in
theorem blockId (c : Option Γ) :
    enc c ⟨0, by omega⟩ :: ((List.ofFn fun i : Fin (BB Γ - 2) =>
      enc c ⟨BB Γ - 2 - i.val, by omega⟩).reverse ++ [enc c ⟨BB Γ - 1, by omega⟩]) = encL c := by
  apply List.ext_getElem (by simp only [List.length_cons, List.length_append, List.length_reverse, List.length_ofFn, List.length_singleton, List.length_nil, encL_length]; omega)
  intro k h1 h2
  simp only [encL, List.getElem_ofFn]
  rcases k with _ | k
  · rfl
  · rw [List.getElem_cons_succ]
    by_cases hk : k < BB Γ - 2
    · rw [List.getElem_append_left (by simpa using hk), List.getElem_reverse, List.getElem_ofFn]
      congr 1; exact Fin.ext (by first | (simp only [Fin.val_mk, List.length_ofFn, List.length_reverse]; omega) | omega)
    · have hk' : k = BB Γ - 2 := by simp only [List.length_cons, List.length_append, List.length_reverse, List.length_ofFn, List.length_singleton, List.length_nil, encL_length] at h1; omega
      rw [List.getElem_append_right (by simp only [List.length_reverse, List.length_ofFn]; omega)]
      simp only [List.length_reverse, List.length_ofFn, List.getElem_singleton]
      congr 1; exact Fin.ext (by first | (simp only [Fin.val_mk, List.length_ofFn, List.length_reverse]; omega) | omega)

theorem p1_init (n : ℕ) :
    run (delta M ι₁ ι₂ hB) (initCfg .init n) 1 = E1 M ι₁ n 0 := by
  rw [run_one, initCfg, step_R _ _ _ _ _ _ _ (d_init M ι₁ ι₂ hB 0)]
  simp only [E1, Nat.sub_zero, Tj, List.append_nil]
  rfl

theorem p1_iter (n j : ℕ) (hj : j < n) :
    ∃ t ≤ 2 * n + 2 * n * BB Γ + 2 * BB Γ + 3,
      run (delta M ι₁ ι₂ hB) (E1 M ι₁ n j) t = E1 M ι₁ n (j + 1) := by
  have hC : ∀ x ∈ Cj ι₁ j, x ≠ 0 := flatR_ne_zero _
  have hCr : ∀ x ∈ (Cj ι₁ j).reverse, x ≠ 0 := fun x hx => hC x (List.mem_reverse.mp hx)
  have hR2 : ∀ x ∈ List.replicate (n - j - 1) (2 : Fin 3), x ≠ 0 := by
    intro x hx; rw [(List.mem_replicate.mp hx).2]; decide
  have hR2r : ∀ x ∈ (List.replicate (n - j - 1) (2 : Fin 3)).reverse, x ≠ 0 :=
    fun x hx => hR2 x (List.mem_reverse.mp hx)
  have hW : ∀ x ∈ List.ofFn (fun i : Fin (BB Γ - 2) => wbw (some (ι₁ true)) i), x ≠ 0 := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    simp only [wbw, dif_pos i.isLt]; exact enc_ne_zero _ _
  have hU : ∀ x ∈ List.ofFn (fun i : Fin (BB Γ - 2) => wbw (some (ι₁ true)) i) ++
      enc (some (ι₁ true)) ⟨0, by omega⟩ :: (Cj ι₁ j).reverse, x ≠ 0 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hW x h
    · rcases List.mem_cons.mp h with h | h
      · rw [h]; exact enc_ne_zero _ _
      · exact hCr x h
  refine ⟨1 + ((List.replicate (n - j - 1) (2 : Fin 3)).length + (1 + ((Cj ι₁ j).length +
    (1 + ((BB Γ - 2) + (1 + ((List.ofFn (fun i : Fin (BB Γ - 2) => wbw (some (ι₁ true)) i) ++ enc (some (ι₁ true)) ⟨0, by omega⟩ :: (Cj ι₁ j).reverse).length +
    (1 + ((List.replicate (n - j - 1) (2 : Fin 3)).reverse.length + 1))))))))), ?_, ?_⟩
  · simp only [List.length_replicate, List.length_append, List.length_cons, List.length_reverse,
      Cj_length, List.length_ofFn]
    have : j * BB Γ ≤ n * BB Γ := Nat.mul_le_mul_right _ hj.le
    have h2 : 2 * n * BB Γ = 2 * (n * BB Γ) := Nat.mul_assoc 2 n (BB Γ)
    omega
  have hrep : List.replicate (n - j) (2 : Fin 3) = 2 :: List.replicate (n - j - 1) 2 := by
    rw [← List.replicate_succ]; congr 1; omega
  have hnj' : n - (j + 1) = n - j - 1 := by omega
  simp only [E1]
  rw [hrep, hnj', List.cons_append, hd_cons, tl_cons]

  rw [run_add, run_one, step_R _ _ _ _ _ _ _ (d_eraseNZ M ι₁ ι₂ hB 2 (by decide))]
  rw [show ∀ Y : List (Fin 3), Y.drop 1 = tl Y from fun _ => rfl,
    show ∀ Y : List (Fin 3), Y.headD 0 = hd Y from fun _ => rfl]

  rw [run_add, walkR (delta M ι₁ ι₂ hB) .walkRaw (fun x hx => d_walkRawNZ M ι₁ ι₂ hB x hx) _ _ _ hR2, Tj_hd]
  rw [run_add, run_one, step_R _ _ _ _ _ _ _ (d_walkRaw0 M ι₁ ι₂ hB)]
  rw [show ∀ Y : List (Fin 3), Y.drop 1 = tl Y from fun _ => rfl,
    show ∀ Y : List (Fin 3), Y.headD 0 = hd Y from fun _ => rfl, Tj_tl]

  rw [run_add, walkR_nil' (delta M ι₁ ι₂ hB) .walkBlk (fun x hx => d_walkBlkNZ M ι₁ ι₂ hB x hx) _ _ hC]
  rw [run_add, run_one, step_R _ _ _ _ _ _ _ (d_walkBlk0 M ι₁ ι₂ hB)]
  rw [show ([] : List (Fin 3)).headD 0 = 0 from rfl, show ([] : List (Fin 3)).drop 1 = [] from rfl]

  have hσ : ∀ i < BB Γ - 2, delta M ι₁ ι₂ hB (wbσ M (i + 1)) 0 =
      some (wbσ M i, wbw (some (ι₁ true)) i, true) := by
    intro i hi
    simp only [wbσ]
    rw [d_wb_lt M ι₁ ι₂ hB _ (by show BB Γ - 1 - (i + 1) + 1 < BB Γ; omega)]
    simp only [wbw, dif_pos hi]
    congr 4 <;> (try simp only [Fin.mk.injEq, Fin.val_mk]) <;> omega
  have h1 : (St.wb ⟨1, by omega⟩ : St M.Q (BB Γ)) = wbσ M (BB Γ - 2) := by
    simp only [wbσ]; congr 2; omega
  rw [h1, run_add, countRW _ (wbσ M) (BB Γ - 2) (wbw (some (ι₁ true))) hσ]
  have h0 : wbσ M (Γ := Γ) 0 = .wb ⟨BB Γ - 1, by omega⟩ := rfl
  rw [h0, run_add, run_one, step_L _ _ _ _ _ _ _ (d_wb_last M ι₁ ι₂ hB _
    (by show ¬ (BB Γ - 1 + 1 < BB Γ); omega) 0)]
  rw [show ∀ Y : List (Fin 3), Y.drop 1 = tl Y from fun _ => rfl,
    show ∀ Y : List (Fin 3), Y.headD 0 = hd Y from fun _ => rfl]

  rw [show List.ofFn (fun i : Fin (BB Γ - 2) => wbw (some (ι₁ true)) i) ++ enc (some (ι₁ true)) ⟨0, by omega⟩ :: ((Cj ι₁ j).reverse ++ 0 ::
      ((List.replicate (n - j - 1) (2 : Fin 3)).reverse ++ 0 :: List.replicate (j + 1) 0)) =
      (List.ofFn (fun i : Fin (BB Γ - 2) => wbw (some (ι₁ true)) i) ++ enc (some (ι₁ true)) ⟨0, by omega⟩ :: (Cj ι₁ j).reverse) ++ 0 ::
      ((List.replicate (n - j - 1) (2 : Fin 3)).reverse ++ 0 :: List.replicate (j + 1) 0) by simp]
  rw [run_add, walkL (delta M ι₁ ι₂ hB) .backBlk (fun x hx => d_backBlkNZ M ι₁ ι₂ hB x hx) _ _ _ hU, hd_cons,
    tl_cons, run_add, run_one, step_L _ _ _ _ _ _ _ (d_backBlk0 M ι₁ ι₂ hB)]
  rw [show ∀ Y : List (Fin 3), Y.drop 1 = tl Y from fun _ => rfl,
    show ∀ Y : List (Fin 3), Y.headD 0 = hd Y from fun _ => rfl]

  rw [run_add, walkL (delta M ι₁ ι₂ hB) .backRaw (fun x hx => d_backRawNZ M ι₁ ι₂ hB x hx) _ _ _ hR2r, hd_cons,
    tl_cons, run_one, step_R _ _ _ _ _ _ _ (d_backRaw0 M ι₁ ι₂ hB)]
  have hblk : (List.ofFn (fun i : Fin (BB Γ - 2) => wbw (some (ι₁ true)) i) ++
      enc (some (ι₁ true)) ⟨0, by omega⟩ :: (Cj ι₁ j).reverse).reverse ++
      [enc (some (ι₁ true)) ⟨BB Γ - 1, by omega⟩] = Cj ι₁ (j + 1) := by
    rw [Cj_succ, ← blockId hB (some (ι₁ true))]
    have hWr : (List.ofFn fun i : Fin (BB Γ - 2) => wbw (some (ι₁ true)) i) =
        (List.ofFn fun i : Fin (BB Γ - 2) => enc (some (ι₁ true)) ⟨BB Γ - 2 - i.val, by omega⟩) := by
      congr 1; funext i; simp only [wbw]; rw [dif_pos i.isLt]
    rw [hWr]
    simp
  rw [hblk]
  simp only [List.reverse_reverse, Tj, List.replicate_succ]
  rfl

theorem p1_all (n : ℕ) : ∀ j ≤ n, ∃ t ≤ j * (2 * n + 2 * n * BB Γ + 2 * BB Γ + 3),
    run (delta M ι₁ ι₂ hB) (E1 M ι₁ n 0) t = E1 M ι₁ n j
  | 0, _ => ⟨0, Nat.zero_le _, rfl⟩
  | j + 1, hj => by
    obtain ⟨t1, ht1, h1⟩ := p1_all n j (by omega)
    obtain ⟨t2, ht2, h2⟩ := p1_iter M ι₁ ι₂ hB n j (by omega)
    exact ⟨t1 + t2, by rw [Nat.succ_mul]; omega, by rw [run_add, h1, h2]⟩

theorem p1_end (n : ℕ) :
    run (delta M ι₁ ι₂ hB) (E1 M ι₁ n n) 1 =
      ⟨some (.rd M.q₀ ⟨0, bb_pos⟩ acc0), List.replicate (n + 2) 0, hd (Cj ι₁ n), tl (Cj ι₁ n)⟩ := by
  simp only [E1, Nat.sub_self, List.replicate_zero, List.nil_append]
  rw [run_one, Tj_hd, step_R _ _ _ _ _ _ _ (d_erase0 M ι₁ ι₂ hB)]
  rw [show ∀ Y : List (Fin 3), Y.drop 1 = tl Y from fun _ => rfl,
    show ∀ Y : List (Fin 3), Y.headD 0 = hd Y from fun _ => rfl, Tj_tl]
  rfl

theorem p1_rel (n : ℕ) (L : List (Fin 3)) (hL : ∀ z ∈ L, z = 0) :
    REL M (M.init ((List.replicate n true).map ι₁))
      ⟨some (.rd M.q₀ ⟨0, bb_pos⟩ acc0), L, hd (Cj ι₁ n), tl (Cj ι₁ n)⟩ := by
  unfold REL
  refine ⟨rfl, L, ?_⟩
  cases n with
  | zero =>
    exact ⟨[], hL, rfl, rfl, rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
  | succ m =>
    refine ⟨encL (some (ι₁ true)), hL, rfl, ?_, ?_, Or.inl rfl⟩ <;>
    simp [Cj, CookPvsNP.TM.init, List.replicate_succ, List.map_replicate]
end AlmostLinearModComp.Composition.U.B2

noncomputable section
open Classical

namespace AlmostLinearModComp.Composition.U.B2

open AlmostLinearModComp.Composition

variable {Γ : Type} [Fintype Γ] (M : CookPvsNP.TM Γ) (ι₁ ι₂ : Bool ↪ Γ) (hB : 2 < BB Γ)

theorem cook_right_len (c : CookPvsNP.Cfg Γ M.Q) :
    (M.step c).right.length ≤ c.right.length + 1 := by
  unfold CookPvsNP.TM.step
  split_ifs
  · omega
  · rcases h : M.δ c.state c.head with ⟨q', s', mv⟩
    cases mv
    · cases hl : c.left <;> simp <;> omega
    · simp <;> omega

theorem cook_run_right (c : CookPvsNP.Cfg Γ M.Q) (m : ℕ) :
    (M.run m c).right.length ≤ c.right.length + m := by
  induction m with
  | zero => simp [CookPvsNP.TM.run]
  | succ m ih =>
    have h := cook_right_len M (M.run m c)
    have e : M.run (m + 1) c = M.step (M.run m c) := Function.iterate_succ_apply' _ _ _
    rw [e]; omega

theorem cook_step_halt (c : CookPvsNP.Cfg Γ M.Q) (h : M.IsHalting c) : M.step c = c := by
  simp [CookPvsNP.TM.step, h]

theorem cook_run_halt (c : CookPvsNP.Cfg Γ M.Q) (h : M.IsHalting c) (i : ℕ) : M.run i c = c := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : M.run (i + 1) c = M.step (M.run i c) := Function.iterate_succ_apply' _ _ _
    rw [e, ih, cook_step_halt M c h]

theorem cook_run_add (c : CookPvsNP.Cfg Γ M.Q) (a b : ℕ) :
    M.run (a + b) c = M.run a (M.run b c) := Function.iterate_add_apply _ _ _ _

theorem out_decomp (l : List (Option Γ)) :
    ∃ j, l = (l.reverse.dropWhile Option.isNone).reverse ++ List.replicate j none := by
  have h1 := List.takeWhile_append_dropWhile (p := Option.isNone) (l := l.reverse)
  have hA : l.reverse.takeWhile Option.isNone =
      List.replicate (l.reverse.takeWhile Option.isNone).length none := by
    apply List.eq_replicate_iff.mpr
    refine ⟨rfl, fun b hb => ?_⟩
    have := List.mem_takeWhile_imp hb
    simpa using this
  refine ⟨(l.reverse.takeWhile Option.isNone).length, ?_⟩
  calc l = (l.reverse).reverse := by simp
    _ = (l.reverse.takeWhile Option.isNone ++ l.reverse.dropWhile Option.isNone).reverse := by
        rw [h1]
    _ = _ := by
        rw [List.reverse_append]
        congr 1
        conv_lhs => rw [hA]
        rw [List.reverse_replicate]

theorem sim_run (m : ℕ) : ∀ (c : CookPvsNP.Cfg Γ M.Q) (o : Cfg (St M.Q (BB Γ))), REL M c o →
    (∀ i < m, ¬ M.IsHalting (M.run i c)) →
    ∃ t ≤ 3 * BB Γ * m, REL M (M.run m c) (run (delta M ι₁ ι₂ hB) o t) := by
  induction m with
  | zero => intro c o h _; exact ⟨0, le_refl _, h⟩
  | succ m ih =>
    intro c o h hnh
    obtain ⟨t1, ht1, h1⟩ := sim_step M ι₁ ι₂ hB c o h (hnh 0 (by omega))
    have hnh' : ∀ i < m, ¬ M.IsHalting (M.run i (M.step c)) := by
      intro i hi
      have e : M.run i (M.step c) = M.run (i + 1) c := (Function.iterate_succ_apply _ _ _).symm
      rw [e]; exact hnh (i + 1) (by omega)
    obtain ⟨t2, ht2, h2⟩ := ih (M.step c) _ h1 hnh'
    refine ⟨t1 + t2, by rw [Nat.mul_succ]; omega, ?_⟩
    rw [run_add, show M.run (m + 1) c = M.run m (M.step c) from Function.iterate_succ_apply _ _ _]
    exact h2

theorem bb_gt (ι₁ : Bool ↪ Γ) : 2 < BB Γ := by
  have h := Fintype.card_le_of_embedding ι₁
  rw [Fintype.card_bool] at h
  simp only [BB, Fintype.card_option]
  omega

theorem whole_run (k : ℕ) (f : List Bool → List Bool)
    (hM : ∀ x : List Bool, M.HaltsWithin (x.length ^ k + k) (x.map ι₁) ∧
      M.output (M.run (x.length ^ k + k) (M.init (x.map ι₁))) = (f x).map (some ∘ ι₂))
    (n : ℕ) :
    ∃ t ≤ 50 * (BB Γ + 1) * ((n + 1) ^ (k + 1) * (k + 2)) ^ 2, ∃ L,
      run (delta M ι₁ ι₂ hB) (initCfg .init n) t =
        ⟨none, L, 0, (f (List.replicate n true)).map bitSymbol⟩ := by
  have hxl : (List.replicate n true).length = n := List.length_replicate
  obtain ⟨hH, hO⟩ := hM (List.replicate n true)
  rw [hxl] at hH hO
  have h0 : (M.init ((List.replicate n true).map ι₁)).right.length ≤ n := by
    simp only [CookPvsNP.TM.init, List.length_tail, List.length_map, List.length_replicate]
    omega
  have hrel0 := p1_rel M ι₁ n (List.replicate (n + 2) 0) (fun z hz => (List.mem_replicate.mp hz).2)
  have hH' : M.IsHalting (M.run (n ^ k + k) (M.init ((List.replicate n true).map ι₁))) := hH
  clear hH
  generalize M.init ((List.replicate n true).map ι₁) = c0 at hH' hO h0 hrel0
  have hex : ∃ m, M.IsHalting (M.run m c0) := ⟨_, hH'⟩
  obtain ⟨m, hmT, hmh, hmin⟩ : ∃ m, m ≤ n ^ k + k ∧ M.IsHalting (M.run m c0) ∧
      ∀ i < m, ¬ M.IsHalting (M.run i c0) :=
    ⟨Nat.find hex, Nat.find_min' hex hH', Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hTm : M.run (n ^ k + k) c0 = M.run m c0 := by
    rw [show n ^ k + k = (n ^ k + k - m) + m by omega, cook_run_add, cook_run_halt M _ hmh]
  have hout : M.output (M.run m c0) = (f (List.replicate n true)).map (some ∘ ι₂) := by
    rw [← hTm]; exact hO

  obtain ⟨t1, ht1, h1⟩ := p1_all M ι₁ ι₂ hB n n le_rfl

  obtain ⟨t2, ht2, h2⟩ := sim_run M ι₁ ι₂ hB m c0 _ hrel0 hmin
  obtain ⟨L', h3⟩ := norm_phase M ι₁ ι₂ hB (M.run m c0) _ h2 hmh

  obtain ⟨j, hj⟩ := out_decomp ((M.run m c0).head :: (M.run m c0).right)
  have hcm : (M.run m c0).head :: (M.run m c0).right =
      (f (List.replicate n true)).map (some ∘ ι₂) ++ List.replicate j none := by
    rw [← hout]; exact hj
  have hR := cook_run_right M c0 m
  generalize hRdef : (M.run m c0).right.length = R at hR
  have hlen : (f (List.replicate n true)).length + j = R + 1 := by
    have := congrArg List.length hcm
    simp only [List.length_cons, List.length_append, List.length_map, List.length_replicate,
      hRdef] at this
    omega
  have hfl : (flatR ((f (List.replicate n true)).map (some ∘ ι₂) ++
      List.replicate j none)).length = BB Γ * (R + 1) := by
    rw [← hcm, flatR_length, List.length_cons, hRdef]
  obtain ⟨t3, ht3, Lx, h4⟩ := copy_all M ι₁ ι₂ hB j (f (List.replicate n true)) [] L' []
    (BB Γ + 4 + 2 * (BB Γ * (R + 1)) + 2 * (R + 1)) rfl rfl
    (by rw [hfl]; simp only [List.length_nil, zero_add]; omega)
  simp only [List.append_nil, List.nil_append] at h4
  refine ⟨1 + t1 + 1 + t2 + 2 * BB Γ + t3, ?_, Lx, ?_⟩
  swap
  · rw [run_add, run_add, run_add, run_add, run_add, p1_init, h1, p1_end, h3, hcm, h4]

  have hN : 1 ≤ (n + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hU1 : 1 ≤ (n + 1) ^ (k + 1) * (k + 2) := by
    have : 1 ≤ k + 2 := by omega
    calc 1 = 1 * 1 := by ring
      _ ≤ (n + 1) ^ (k + 1) * (k + 2) := Nat.mul_le_mul hN this
  have hnU : n ≤ (n + 1) ^ (k + 1) * (k + 2) := by
    have h1' : n + 1 ≤ (n + 1) ^ (k + 1) := by
      calc n + 1 = (n + 1) ^ 1 := by ring
        _ ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have : (n + 1) ^ (k + 1) ≤ (n + 1) ^ (k + 1) * (k + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hmU : m ≤ (n + 1) ^ (k + 1) * (k + 2) := by
    have hp : n ^ k ≤ (n + 1) ^ (k + 1) := by
      calc n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (by omega) _
        _ ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hk : k * 1 ≤ k * (n + 1) ^ (k + 1) := Nat.mul_le_mul_left _ hN
    have : (n + 1) ^ (k + 1) * (k + 2) = k * (n + 1) ^ (k + 1) + 2 * (n + 1) ^ (k + 1) := by
      ring
    omega
  generalize (n + 1) ^ (k + 1) * (k + 2) = U at hU1 hnU hmU ⊢
  have hRU : R ≤ 2 * U := by omega
  have hfU : (f (List.replicate n true)).length + 1 ≤ 2 * U + 2 := by omega
  have p1 : t1 ≤ U * (2 * U + 2 * U * BB Γ + 2 * BB Γ + 3) := by
    calc t1 ≤ n * (2 * n + 2 * n * BB Γ + 2 * BB Γ + 3) := ht1
      _ ≤ U * (2 * U + 2 * U * BB Γ + 2 * BB Γ + 3) := by
        apply Nat.mul_le_mul hnU
        have : n * BB Γ ≤ U * BB Γ := Nat.mul_le_mul_right _ hnU
        nlinarith
  have p3 : t3 ≤ (2 * U + 2) * (BB Γ + 4 + 2 * (BB Γ * (R + 1)) + 2 * (R + 1)) :=
    le_trans ht3 (Nat.mul_le_mul_right _ hfU)
  have hK : BB Γ + 4 + 2 * (BB Γ * (R + 1)) + 2 * (R + 1) ≤
      (3 * BB Γ + 6) + (2 * BB Γ + 2) * (2 * U) := by
    have : (2 * BB Γ + 2) * R ≤ (2 * BB Γ + 2) * (2 * U) := Nat.mul_le_mul_left _ hRU
    nlinarith
  have p2 : t2 ≤ 3 * BB Γ * U := le_trans ht2 (Nat.mul_le_mul_left _ hmU)
  nlinarith [Nat.mul_le_mul_left (2 * U + 2) hK, Nat.mul_le_mul_left (BB Γ) hU1,
    Nat.mul_le_mul hU1 hU1, Nat.mul_le_mul_left (U * BB Γ) hU1, Nat.mul_le_mul_left U hU1,
    Nat.mul_le_mul_left (BB Γ * U) hU1]

end AlmostLinearModComp.Composition.U.B2

namespace AlmostLinearModComp.Composition.U

open AlmostLinearModComp.Composition

open Classical in

theorem machine_of_cook (f : List Bool → List Bool) (hf : CookPvsNP.PolyTimeComputable f) :
    ∃ (M : CircuitMachine) (A k : ℕ), 0 < A ∧ ∀ n : ℕ, ∃ t ≤ A * (n + 1) ^ k,
      (machineRun M n t).state = none ∧ (machineRun M n t).head = 0 ∧
      (machineRun M n t).right = (f (List.replicate n true)).map bitSymbol := by
  obtain ⟨Γ, hΓ, ι₁, ι₂, M, k, hM⟩ := hf
  have hB := B2.bb_gt ι₁
  refine ⟨B2.toCM (B2.delta M ι₁ ι₂ hB) .init, 50 * (B2.BB Γ + 1) * (k + 2) ^ 2, 2 * (k + 1),
    by positivity, fun n => ?_⟩
  obtain ⟨t, ht, L, h⟩ := B2.whole_run M ι₁ ι₂ hB k f hM n
  refine ⟨t, ?_, ?_⟩
  · calc t ≤ 50 * (B2.BB Γ + 1) * ((n + 1) ^ (k + 1) * (k + 2)) ^ 2 := ht
      _ = 50 * (B2.BB Γ + 1) * (k + 2) ^ 2 * (n + 1) ^ (2 * (k + 1)) := by
        rw [mul_pow, ← pow_mul]; ring
  · rw [B2.machineRun_eq, h]
    exact ⟨rfl, rfl, rfl⟩

end AlmostLinearModComp.Composition.U

open AlmostLinearModComp.Composition in
theorem solution (f : List Bool → List Bool) (hf : CookPvsNP.PolyTimeComputable f) :
    ∃ (M : CircuitMachine) (A k : ℕ), 0 < A ∧ ∀ n : ℕ, ∃ t ≤ A * (n + 1) ^ k,
      (machineRun M n t).state = none ∧ (machineRun M n t).head = 0 ∧
      (machineRun M n t).right = (f (List.replicate n true)).map bitSymbol :=
  AlmostLinearModComp.Composition.U.machine_of_cook f hf
