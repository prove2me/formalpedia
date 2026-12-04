-- Prove2me | solution 1 for RoundOptVSS.Supplement.theorem_8_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:02:33.724291+00:00
-- url     : https://prove2.me/submissions/812d5fee-a295-4715-b785-3845bb2e96cb

import Mathlib
import Definitions.hex_46.hex_ed.Def_RoundOptVSS_Model
import Definitions.hex_17.hex_2d.Def_RoundOptVSS_Supplement_Cost
import Definitions.hex_7c.hex_db.Def_RoundOptVSS_Supplement_KeyUniform
import Definitions.hex_36.hex_79.Def_RoundOptVSS_Supplement_Compiler
import Theorems.hex_55.hex_15.Thm_RoundOptVSS_lemma_8_5_8_6
import Theorems.hex_b2.hex_2e.Thm_RoundOptVSS_Supplement_theorem_8_7_localComputation

section
open scoped ENNReal

namespace RoundOptVSS.Supplement.Dev87

open RoundOptVSS RoundOptVSS.Supplement

/-! ## Supports -/

theorem pmfPi_support {α : Type} : ∀ (n : ℕ) (f : Fin n → PMF α) (c : Fin n → α),
    c ∈ (pmfPi n f).support ↔ ∀ i, c i ∈ (f i).support := by
  intro n
  induction n with
  | zero =>
    intro f c
    simp only [pmfPi, PMF.support_pure, Set.mem_singleton_iff]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | succ n ih =>
    intro f c
    simp only [pmfPi, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, ih]
    constructor
    · rintro ⟨a, ha, r, hr, rfl⟩ i
      refine Fin.cases ?_ ?_ i
      · simpa using ha
      · intro j; simpa using hr j
    · intro h
      exact ⟨c 0, h 0, fun i => c i.succ, fun i => h i.succ, Fin.cons_self_tail c⟩

/-- A coin list is a legal answer to a request. -/
def Fits (c L : List ℕ) : Prop := List.Forall₂ (fun v N => v < max N 1) c L

theorem coinPMF_support : ∀ (L c : List ℕ), c ∈ (coinPMF L).support ↔ Fits c L := by
  intro L
  induction L with
  | nil =>
    intro c
    simp [coinPMF, Fits]
  | cons N L ih =>
    intro c
    simp only [coinPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, ih, Fits,
      List.forall₂_cons_right_iff, PMF.mem_support_uniformOfFintype, true_and]
    constructor
    · rintro ⟨v, w, hw, rfl⟩
      refine ⟨v, w, ?_, hw, rfl⟩
      have := v.isLt
      omega
    · rintro ⟨a, l, ha, hl, rfl⟩
      exact ⟨⟨a, by omega⟩, l, hl, rfl⟩

variable {Msg St V : Type}

theorem runRound_support (prot : Protocol Msg St V) (P : Params) (C : Finset (Fin P.n))
    (r : Fin 4) (st : Fin P.n → St) {τ : Type}
    (adv : AdvObs P Msg → PMF (AdvChoice P Msg × τ)) (p : RoundRec P Msg × τ)
    (hp : p ∈ (runRound prot P C r st adv).support) :
    ∃ cs : AdvChoice P Msg,
      (∀ i, Fits (p.1.coins i) (prot.coins P i r (st i))) ∧
      (∀ i j, p.1.priv i j = capped prot P
        (if i ∈ C then cs.1 i j else some ((prot.send P i r (st i) (p.1.coins i)).1 j))) ∧
      (∀ i, p.1.bcast i = capped prot P
        (if i ∈ C then cs.2 i else some (prot.send P i r (st i) (p.1.coins i)).2)) := by
  unfold runRound at hp
  rw [PMF.mem_support_bind_iff] at hp
  obtain ⟨c, hc, hp⟩ := hp
  rw [PMF.mem_support_map_iff] at hp
  obtain ⟨cs, _, rfl⟩ := hp
  rw [pmfPi_support] at hc
  exact ⟨cs.1, fun i => (coinPMF_support _ _).1 (hc i), fun _ _ => rfl, fun _ => rfl⟩

/-- A round against a fixed corrupt choice: any legal coin vector gives an outcome in the support. -/
theorem runRound_pure_mem (prot : Protocol Msg St V) (P : Params) (C : Finset (Fin P.n))
    (r : Fin 4) (st : Fin P.n → St) (ch : AdvChoice P Msg) (c : Fin P.n → List ℕ)
    (hc : ∀ i, Fits (c i) (prot.coins P i r (st i))) :
    ∃ rr : RoundRec P Msg,
      (rr, ()) ∈ (runRound prot P C r st (fun _ => PMF.pure (ch, ()))).support ∧
      rr.coins = c ∧
      (∀ i j, rr.priv i j = capped prot P
        (if i ∈ C then ch.1 i j else some ((prot.send P i r (st i) (c i)).1 j))) ∧
      (∀ i, rr.bcast i = capped prot P
        (if i ∈ C then ch.2 i else some (prot.send P i r (st i) (c i)).2)) := by
  refine ⟨⟨c,
    fun i j => capped prot P (if i ∈ C then ch.1 i j else some ((prot.send P i r (st i) (c i)).1 j)),
    fun i => capped prot P (if i ∈ C then ch.2 i else some (prot.send P i r (st i) (c i)).2),
    fun i => (prot.send P i r (st i) (c i)).1,
    fun i => (prot.send P i r (st i) (c i)).2⟩, ?_, rfl, fun _ _ => rfl, fun _ => rfl⟩
  unfold runRound
  rw [PMF.mem_support_bind_iff]
  refine ⟨c, (pmfPi_support _ _ _).2 (fun i => (coinPMF_support _ _).2 (hc i)), ?_⟩
  rw [PMF.mem_support_map_iff]
  exact ⟨(ch, ()), by simp, rfl⟩

theorem exists_fits : ∀ L : List ℕ, ∃ c, Fits c L := by
  intro L
  refine ⟨L.map fun _ => 0, ?_⟩
  unfold Fits
  induction L with
  | nil => exact List.Forall₂.nil
  | cons a l ih => exact List.Forall₂.cons (by simp) ih

/-- The facts about a sharing outcome that the support gives. -/
structure ShareFacts (prot : Protocol Msg St V) (P : Params) (C : Finset (Fin P.n))
    (x : Fin P.h → V) {σ : Type} (o : ShareOutcome P Msg St V σ) : Prop where
  inputs : o.inputs = fun i => if i = P.dealer then some x else none
  st0 : o.states 0 = fun i => prot.init P i (if i = P.dealer then some x else none)
  next : ∀ r : Fin 3, o.states r.succ = nextStates prot P r.castSucc (o.states r.castSucc) (o.rounds r)
  round : ∀ r : Fin 3, ∃ cs : AdvChoice P Msg,
      (∀ i, Fits ((o.rounds r).coins i) (prot.coins P i r.castSucc (o.states r.castSucc i))) ∧
      (∀ i j, (o.rounds r).priv i j = capped prot P
        (if i ∈ C then cs.1 i j else some ((prot.send P i r.castSucc (o.states r.castSucc i)
          ((o.rounds r).coins i)).1 j))) ∧
      (∀ i, (o.rounds r).bcast i = capped prot P
        (if i ∈ C then cs.2 i else some (prot.send P i r.castSucc (o.states r.castSucc i)
          ((o.rounds r).coins i)).2))

theorem shareExec_facts (prot : Protocol Msg St V) (P : Params) (C : Finset (Fin P.n))
    (x : Fin P.h → V) (A : ShareAdv P Msg V) (o : ShareOutcome P Msg St V A.σ)
    (ho : o ∈ (shareExec prot P C x A).support) : ShareFacts prot P C x o := by
  unfold shareExec at ho
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ho
  obtain ⟨s0, _, p0, h0, p1, h1, p2, h2, rfl⟩ := ho
  have f0 := runRound_support _ _ _ _ _ _ _ h0
  have f1 := runRound_support _ _ _ _ _ _ _ h1
  have f2 := runRound_support _ _ _ _ _ _ _ h2
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro r
    fin_cases r <;> rfl
  · intro r
    fin_cases r
    · exact f0
    · exact f1
    · exact f2

theorem exec_facts (prot : Protocol Msg St V) (P : Params) (C : Finset (Fin P.n))
    (x : Fin P.h → V) (A : ShareAdv P Msg V) (B : RecAdv A) (o : Outcome P Msg St V A.σ)
    (ho : o ∈ (exec prot P C x A B).support) :
    ShareFacts prot P C x o.share ∧
    (∃ cs : AdvChoice P Msg,
      (∀ i j, o.recon.priv i j = capped prot P
        (if i ∈ C then cs.1 i j else some ((prot.send P i 3 (o.share.states 3 i)
          (o.recon.coins i)).1 j))) ∧
      (∀ i, o.recon.bcast i = capped prot P
        (if i ∈ C then cs.2 i else some (prot.send P i 3 (o.share.states 3 i)
          (o.recon.coins i)).2))) ∧
    (∀ i, o.out i = prot.output P i (prot.recv P i 3 (o.share.states 3 i) (o.recon.coins i)
      (fun j => o.recon.priv j i) o.recon.bcast)) := by
  unfold exec at ho
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ho
  obtain ⟨s, hs, p, hp, rfl⟩ := ho
  obtain ⟨cs, _, h1, h2⟩ := runRound_support _ _ _ _ _ _ _ hp
  exact ⟨shareExec_facts _ _ _ _ _ _ hs, ⟨cs, h1, h2⟩, fun _ => rfl⟩

/-- Building an execution against a fixed (history-independent) corrupt strategy from a run of
states: states and coins given round by round. -/
theorem exists_exec (prot : Protocol Msg St V) (P : Params) (C : Finset (Fin P.n))
    (x : Fin P.h → V) (st : Fin 4 → Fin P.n → St) (coins : Fin 3 → Fin P.n → List ℕ)
    (ch : Fin 3 → AdvChoice P Msg)
    (h0 : st 0 = fun i => prot.init P i (if i = P.dealer then some x else none))
    (hfit : ∀ (r : Fin 3) i, Fits (coins r i) (prot.coins P i r.castSucc (st r.castSucc i)))
    (hnext : ∀ (r : Fin 3) i, st r.succ i = prot.recv P i r.castSucc (st r.castSucc i) (coins r i)
      (fun j => capped prot P (if j ∈ C then (ch r).1 j i
        else some ((prot.send P j r.castSucc (st r.castSucc j) (coins r j)).1 i)))
      (fun j => capped prot P (if j ∈ C then (ch r).2 j
        else some (prot.send P j r.castSucc (st r.castSucc j) (coins r j)).2))) :
    ∃ (A : ShareAdv P Msg V) (B : RecAdv A), ∃ o ∈ (exec prot P C x A B).support,
      o.share.states = st := by
  let A : ShareAdv P Msg V :=
    ⟨Unit, fun _ => PMF.pure (), fun r _ _ => PMF.pure (ch r, ())⟩
  let B : RecAdv A := fun _ _ => PMF.pure (ch 0)
  refine ⟨A, B, ?_⟩
  obtain ⟨r0, m0, c0, p0, b0⟩ := runRound_pure_mem prot P C 0 (st 0) (ch 0) (coins 0) (hfit 0)
  obtain ⟨r1, m1, c1, p1, b1⟩ := runRound_pure_mem prot P C 1 (st 1) (ch 1) (coins 1) (hfit 1)
  obtain ⟨r2, m2, c2, p2, b2⟩ := runRound_pure_mem prot P C 2 (st 2) (ch 2) (coins 2) (hfit 2)
  have e1 : nextStates prot P 0 (st 0) r0 = st 1 := by
    funext i
    have := hnext 0 i
    unfold nextStates
    rw [c0, funext b0, funext fun j => p0 j i]
    exact this.symm
  have e2 : nextStates prot P 1 (st 1) r1 = st 2 := by
    funext i
    have := hnext 1 i
    unfold nextStates
    rw [c1, funext b1, funext fun j => p1 j i]
    exact this.symm
  have e3 : nextStates prot P 2 (st 2) r2 = st 3 := by
    funext i
    have := hnext 2 i
    unfold nextStates
    rw [c2, funext b2, funext fun j => p2 j i]
    exact this.symm
  let o : ShareOutcome P Msg St V Unit :=
    ⟨fun i => if i = P.dealer then some x else none, ![r0, r1, r2], st, ()⟩
  have hshare : (show ShareOutcome P Msg St V A.σ from o) ∈ (shareExec prot P C x A).support := by
    unfold shareExec
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    refine ⟨(), by simp [A], (r0, ()), ?_, (r1, ()), ?_, (r2, ()), ?_, ?_⟩
    · rw [← h0]; exact m0
    · rw [← h0, e1]; exact m1
    · rw [← h0, e1, e2]; exact m2
    · rw [← h0, e1, e2, e3]
      have : (![st 0, st 1, st 2, st 3] : Fin 4 → Fin P.n → St) = st := by
        funext r; fin_cases r <;> rfl
      rw [this]
  obtain ⟨cc, hcc⟩ : ∃ cc : Fin P.n → List ℕ, ∀ i, Fits (cc i) (prot.coins P i 3 (st 3 i)) :=
    ⟨fun i => (exists_fits (prot.coins P i 3 (st 3 i))).choose,
      fun i => (exists_fits (prot.coins P i 3 (st 3 i))).choose_spec⟩
  obtain ⟨r3, m3, -⟩ := runRound_pure_mem prot P C 3 (st 3) (ch 0) cc hcc
  refine ⟨⟨o, r3, nextStates prot P 3 (st 3) r3,
    fun i => prot.output P i (nextStates prot P 3 (st 3) r3 i)⟩, ?_, rfl⟩
  unfold exec
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  refine ⟨o, hshare, (r3, ()), ?_, rfl⟩
  have : (fun obs => (B o.adv obs).map fun c => (c, ()))
      = fun _ : AdvObs P Msg => PMF.pure (ch 0, ()) := by
    funext obs
    simp [B, PMF.pure_map]
  show (r3, ()) ∈ (runRound prot P C 3 (st 3) fun obs => (B o.adv obs).map fun c => (c, ())).support
  rw [this]
  exact m3

/-! ## Lists -/

theorem instList_getElem? (n : ℕ) (a : Option (Fin n)) : (instList n)[instPos a]? = some a := by
  cases a with
  | none => rfl
  | some b => simp [instList, instPos, b.isLt]

theorem map_instList_getElem? {α : Type} (n : ℕ) (f : Option (Fin n) → α) (a : Option (Fin n)) :
    ((instList n).map f)[instPos a]? = some (f a) := by
  rw [List.getElem?_map, instList_getElem?]; rfl

theorem map_instList_getD {α : Type} (n : ℕ) (f : Option (Fin n) → α) (a : Option (Fin n)) (d : α) :
    ((instList n).map f).getD (instPos a) d = f a := by
  rw [List.getD_eq_getElem?_getD, map_instList_getElem?]; rfl

theorem instList_length (n : ℕ) : (instList n).length = n + 1 := by simp [instList]

theorem instPos_le {n : ℕ} (a : Option (Fin n)) : instPos a ≤ n := by
  cases a with
  | none => simp [instPos]
  | some b => simpa [instPos] using b.isLt

theorem instList_mem {n : ℕ} (a : Option (Fin n)) : a ∈ instList n := by
  cases a <;> simp [instList]

/-- Cutting a legal answer to a concatenated request along the request lengths. -/
theorem splitBy_fits {α : Type} (f : α → List ℕ) : ∀ (l : List α) (c : List ℕ),
    Fits c (l.flatMap f) → ∀ (k : ℕ) (a : α), l[k]? = some a →
      Fits ((splitBy (l.map fun a => (f a).length) c).getD k []) (f a) := by
  intro l
  induction l with
  | nil => intro c _ k a h; simp at h
  | cons b l ih =>
    intro c hc k a hk
    rw [List.flatMap_cons] at hc
    unfold Fits at hc
    have h1 := List.forall₂_take_append c (f b) (l.flatMap f) hc
    have h2 := List.forall₂_drop_append c (f b) (l.flatMap f) hc
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simpa [splitBy, Fits] using h1
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      simpa [splitBy] using ih _ h2 k a hk

theorem digits_fits : ∀ (Ns : List ℕ) (v : ℕ), Fits (digits Ns v) Ns := by
  intro Ns
  induction Ns with
  | nil => intro v; exact List.Forall₂.nil
  | cons N Ns ih => intro v; exact List.Forall₂.cons (Nat.mod_lt _ (by omega)) (ih _)

theorem flatMap_const_getD {α β : Type} (g : α → List β) (ℓ : ℕ) (d : β) : ∀ (l : List α),
    (∀ a, (g a).length = ℓ) → ∀ (k r : ℕ) (a : α), l[k]? = some a → r < ℓ →
      (l.flatMap g).getD (k * ℓ + r) d = (g a).getD r d := by
  intro l
  induction l with
  | nil => intro _ k r a h; simp at h
  | cons b l ih =>
    intro hlen k r a hk hr
    rw [List.flatMap_cons]
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rw [Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [hlen]; exact hr)]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      have h := ih hlen k r a hk hr
      rw [List.getD_eq_getElem?_getD] at h ⊢
      rw [List.getElem?_append_right (by rw [hlen, Nat.succ_mul]; omega)]
      have e : (k + 1) * ℓ + r - (g b).length = k * ℓ + r := by
        rw [hlen, Nat.succ_mul]; omega
      rw [e]
      exact h

theorem flatMap_const_length {α β : Type} (g : α → List β) (ℓ : ℕ) : ∀ (l : List α),
    (∀ a, (g a).length = ℓ) → (l.flatMap g).length = l.length * ℓ := by
  intro l h
  induction l with
  | nil => simp
  | cons b l ih => simp [h, ih, Nat.succ_mul, Nat.add_comm]

/-! ## The compiled protocol -/

variable {𝔼 Op : Type} [Field 𝔼] [Fintype 𝔼]
variable (S : BTD 𝔼 Msg St Op) (Search : SearchFn S) (lam : Params → 𝔼)

theorem capped_comp (P : Params) (m : Option (CMsg Msg Op 𝔼)) :
    capped (compiled S Search lam) P m = m := by
  cases m <;> simp [capped, compiled, Option.filter]

/-- The instance coins cut from a legal compiled answer are a legal answer for the instance. -/
theorem instCoins_fits (P : Params) (i : Fin P.n) (r : Fin 4) (hr : r.val < 3)
    (st : CSt St Msg Op 𝔼) (c : List ℕ) (hc : Fits c (compCoins S P i r st))
    (a : Option (Fin P.n)) :
    Fits (instCoins S P i r st c a)
      (S.prot.coins (S.instParams P a) i r (instStates S P i r st c a)) := by
  by_cases h0 : r.val = 0
  · have hr0 : r = 0 := Fin.ext h0
    subst hr0
    unfold instCoins instStates
    simp only [Fin.val_zero, if_true]
    unfold compCoins at hc
    simp only [Fin.val_zero, if_true] at hc
    split
    · next ha =>
      subst ha
      have : instInit S P i st (drawnMask S P c) (some i)
          = S.prot.init (maskParams P (S.mlen P) i) i (some (drawnMask S P c)) := by
        simp [instInit]
      rw [this]
      exact digits_fits _ _
    · next ha =>
      have hsame : ∀ a' : Option (Fin P.n), a' ≠ some i →
          instInit S P i st (drawnMask S P c) a' = instInit S P i st 0 a' := by
        intro a' ha'
        cases a' with
        | none => rfl
        | some b =>
          have : b ≠ i := fun h => ha' (by rw [h])
          simp [instInit, this]
      rw [hsame a ha]
      have hc2 : Fits (c.drop (S.mlen P + 1))
          (((instList P.n).filter fun a' => a' ≠ some i).flatMap fun a' =>
            S.prot.coins (S.instParams P a') i 0 (instInit S P i st 0 a')) := by
        have hlen : (List.replicate (S.mlen P) (Fintype.card 𝔼) ++ [bigModulus S P i]).length
            = S.mlen P + 1 := by simp
        have := List.forall₂_drop_append c _ _ hc
        rw [hlen] at this
        have e : ∀ l : List (Option (Fin P.n)),
            (l.flatMap fun a => if a = some i then [] else
              S.prot.coins (S.instParams P a) i 0 (instInit S P i st 0 a))
            = (l.filter fun a' => a' ≠ some i).flatMap fun a' =>
                S.prot.coins (S.instParams P a') i 0 (instInit S P i st 0 a') := by
          intro l
          induction l with
          | nil => rfl
          | cons b l ih =>
            rw [List.flatMap_cons, ih, List.filter_cons]
            by_cases hb : b = some i
            · simp [hb]
            · simp [hb]
        rw [e] at this
        exact this
      refine splitBy_fits (fun a' => S.prot.coins (S.instParams P a') i 0
        (instInit S P i st 0 a')) _ _ hc2 _ a ?_
      have hm : a ∈ (instList P.n).filter fun a' => a' ≠ some i :=
        List.mem_filter.2 ⟨instList_mem a, by simpa using ha⟩
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hm), List.getElem_idxOf]
  · unfold instCoins instStates
    simp only [h0, if_false]
    unfold compCoins at hc
    simp only [h0, if_false, hr, if_true] at hc
    exact splitBy_fits (fun a' => S.prot.coins (S.instParams P a') i r (S.instSt st a'))
      _ _ hc _ a (instList_getElem? _ a)

theorem comp_send (P : Params) (i : Fin P.n) (r : Fin 4) (hr : r.val < 3)
    (st : CSt St Msg Op 𝔼) (c : List ℕ) :
    (compiled S Search lam).send P i r st c =
      (fun j => ⟨(instList P.n).map fun a =>
          (S.prot.send (S.instParams P a) i r (instStates S P i r st c a)
            (instCoins S P i r st c a)).1 j, [], [], []⟩,
        ⟨(instList P.n).map fun a =>
          (S.prot.send (S.instParams P a) i r (instStates S P i r st c a)
            (instCoins S P i r st c a)).2,
          if r.val = 1 then deposit S lam P i st else [], [], []⟩) := by
  simp only [compiled, hr, if_true]

theorem comp_recv (P : Params) (i : Fin P.n) (r : Fin 4) (hr : r.val < 3)
    (st : CSt St Msg Op 𝔼) (c : List ℕ) (pr bc : Fin P.n → Option (CMsg Msg Op 𝔼)) :
    (compiled S Search lam).recv P i r st c pr bc =
      { input := st.input
        R := if r.val = 0 then List.ofFn (drawnMask S P c) else st.R
        inst := (instList P.n).map fun a =>
          S.prot.recv (S.instParams P a) i r (instStates S P i r st c a)
            (instCoins S P i r st c a) (fun j => instIn S P a (pr j))
            (fun j => instIn S P a (bc j))
        dep := if r.val = 1 then List.ofFn fun j => (bc j).map CMsg.dep else st.dep
        recon := st.recon } := by
  simp only [compiled, hr, if_true]

theorem comp_instSt_recv (P : Params) (i : Fin P.n) (r : Fin 4) (hr : r.val < 3)
    (st : CSt St Msg Op 𝔼) (c : List ℕ) (pr bc : Fin P.n → Option (CMsg Msg Op 𝔼))
    (a : Option (Fin P.n)) :
    S.instSt ((compiled S Search lam).recv P i r st c pr bc) a =
      S.prot.recv (S.instParams P a) i r (instStates S P i r st c a)
        (instCoins S P i r st c a) (fun j => instIn S P a (pr j)) (fun j => instIn S P a (bc j)) := by
  rw [comp_recv S Search lam P i r hr]
  exact map_instList_getD P.n (fun a => S.prot.recv (S.instParams P a) i r (instStates S P i r st c a)
    (instCoins S P i r st c a) (fun j => instIn S P a (pr j)) (fun j => instIn S P a (bc j))) a
    S.defaultSt

/-- The parts of a sharing outcome of the compiled protocol. -/
structure CompFacts (P : Params) (x : Fin P.h → 𝔼) {σ : Type}
    (o : ShareOutcome P (CMsg Msg Op 𝔼) (CSt St Msg Op 𝔼) 𝔼 σ) : Prop where
  inputSt : ∀ (r : Fin 4) i, (o.states r i).input =
    (if i = P.dealer then some (List.ofFn x) else none)
  R : ∀ (r : Fin 4), r ≠ 0 → ∀ i,
    (o.states r i).R = List.ofFn (drawnMask S P ((o.rounds 0).coins i))
  dep : ∀ i, (o.states 3 i).dep = List.ofFn fun j => ((o.rounds 1).bcast j).map CMsg.dep
  len : ∀ i, (o.states 3 i).inst.length = P.n + 1

theorem compFacts (P : Params) (C : Finset (Fin P.n)) (x : Fin P.h → 𝔼) {σ : Type}
    (o : ShareOutcome P (CMsg Msg Op 𝔼) (CSt St Msg Op 𝔼) 𝔼 σ)
    (F : ShareFacts (compiled S Search lam) P C x o) : CompFacts S P x o := by
  have n0 : ∀ i, o.states 1 i = (compiled S Search lam).recv P i 0 (o.states 0 i)
      ((o.rounds 0).coins i) (fun j => (o.rounds 0).priv j i) (o.rounds 0).bcast :=
    fun i => congrFun (F.next 0) i
  have n1 : ∀ i, o.states 2 i = (compiled S Search lam).recv P i 1 (o.states 1 i)
      ((o.rounds 1).coins i) (fun j => (o.rounds 1).priv j i) (o.rounds 1).bcast :=
    fun i => congrFun (F.next 1) i
  have n2 : ∀ i, o.states 3 i = (compiled S Search lam).recv P i 2 (o.states 2 i)
      ((o.rounds 2).coins i) (fun j => (o.rounds 2).priv j i) (o.rounds 2).bcast :=
    fun i => congrFun (F.next 2) i
  have s0 : ∀ i, o.states 0 i = ⟨if i = P.dealer then some (List.ofFn x) else none, [], [], [], []⟩ := by
    intro i
    rw [F.st0]
    simp only [compiled]
    split <;> rfl
  have h0 : (0 : Fin 4).val < 3 := by decide
  have h1 : (1 : Fin 4).val < 3 := by decide
  have h2 : (2 : Fin 4).val < 3 := by decide
  have e1 := fun i => (n0 i).trans (comp_recv S Search lam P i 0 h0 _ _ _ _)
  have e2 := fun i => (n1 i).trans (comp_recv S Search lam P i 1 h1 _ _ _ _)
  have e3 := fun i => (n2 i).trans (comp_recv S Search lam P i 2 h2 _ _ _ _)
  have v1 : (1 : Fin 4).val = 1 := rfl
  have v2 : (2 : Fin 4).val = 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r i
    have a0 : (o.states 0 i).input = (if i = P.dealer then some (List.ofFn x) else none) := by
      rw [s0]
    have a1 : (o.states 1 i).input = (if i = P.dealer then some (List.ofFn x) else none) := by
      rw [e1]; exact a0
    have a2 : (o.states 2 i).input = (if i = P.dealer then some (List.ofFn x) else none) := by
      rw [e2]; exact a1
    have a3 : (o.states 3 i).input = (if i = P.dealer then some (List.ofFn x) else none) := by
      rw [e3]; exact a2
    fin_cases r
    exacts [a0, a1, a2, a3]
  · intro r hr i
    have a1 : (o.states 1 i).R = List.ofFn (drawnMask S P ((o.rounds 0).coins i)) := by
      rw [e1]; simp
    have a2 : (o.states 2 i).R = List.ofFn (drawnMask S P ((o.rounds 0).coins i)) := by
      rw [e2]; simpa [v1] using a1
    have a3 : (o.states 3 i).R = List.ofFn (drawnMask S P ((o.rounds 0).coins i)) := by
      rw [e3]; simpa [v2] using a2
    fin_cases r
    exacts [absurd rfl hr, a1, a2, a3]
  · intro i
    have a2 : (o.states 2 i).dep = List.ofFn fun j => ((o.rounds 1).bcast j).map CMsg.dep := by
      rw [e2]; simp [v1]
    rw [e3]; simpa [v2] using a2
  · intro i
    rw [e3]; simp [instList_length]

/-- Every instance of a compiled execution is a run of `S`, so `vkey = vkey1` holds in it. -/
theorem vkey_eq (AdmK : Params → Prop) (hbtd : IsBTDOn AdmK S) (P : Params) (hP : P.Valid)
    (C : Finset (Fin P.n)) (hC : C.card ≤ P.t) (x : Fin P.h → 𝔼) {σ : Type}
    (o : ShareOutcome P (CMsg Msg Op 𝔼) (CSt St Msg Op 𝔼) 𝔼 σ)
    (F : ShareFacts (compiled S Search lam) P C x o) (a : Option (Fin P.n))
    (hAdm : AdmK (S.instParams P a)) (j : Fin P.n) (hj : j ∉ C) :
    S.vkey (S.instParams P a) j (S.instSt (o.states 3 j) a)
      = S.vkey1 (S.instParams P a) j (S.instSt (o.states 1 j) a) := by
  have CF := compFacts S Search lam P C x o F
  -- the input of the instance
  let xa : Fin (S.instParams P a).h → 𝔼 :=
    match a with
    | none => x
    | some b => drawnMask S P ((o.rounds 0).coins b)
  let st : Fin 4 → Fin P.n → St := fun r i =>
    if r.val = 0 then instInit S P i (o.states 0 i) (drawnMask S P ((o.rounds 0).coins i)) a
    else S.instSt (o.states r i) a
  let coins : Fin 3 → Fin P.n → List ℕ := fun r i =>
    instCoins S P i r.castSucc (o.states r.castSucc i) ((o.rounds r).coins i) a
  let ch : Fin 3 → AdvChoice (S.instParams P a) Msg := fun r =>
    (fun i k => ((o.rounds r).priv i k).bind fun cm => cm.inst[instPos a]?,
     fun i => ((o.rounds r).bcast i).bind fun cm => cm.inst[instPos a]?)
  have hr3 : ∀ r : Fin 3, r.castSucc.val < 3 := fun r => r.isLt
  have hstates : ∀ (r : Fin 3) i, instStates S P i r.castSucc (o.states r.castSucc i)
      ((o.rounds r).coins i) a = st r.castSucc i := by
    intro r i
    unfold instStates
    simp only [st]
    by_cases h : r.castSucc.val = 0
    · have : r = 0 := Fin.ext h
      subst this
      simp
    · simp only [h, if_false]
  have h0 : st 0 = fun i => S.prot.init (S.instParams P a) i
      (if i = (S.instParams P a).dealer then some xa else none) := by
    funext i
    have hin := CF.inputSt 0 i
    cases a with
    | none =>
      show S.prot.init P i ((o.states 0 i).input.map fun l r => l.getD r 0)
        = S.prot.init P i (if i = P.dealer then some x else none)
      rw [hin]
      split
      · simp only [Option.map_some]
        congr 2
        funext r
        simp [List.getD_eq_getElem?_getD]
      · rfl
    | some b =>
      show S.prot.init (maskParams P (S.mlen P) b) i
          (if b = i then some (drawnMask S P ((o.rounds 0).coins i)) else none)
        = S.prot.init (maskParams P (S.mlen P) b) i
          (if i = b then some (drawnMask S P ((o.rounds 0).coins b)) else none)
      by_cases h : b = i
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h)]
  have hfit : ∀ (r : Fin 3) i, Fits (coins r i)
      (S.prot.coins (S.instParams P a) i r.castSucc (st r.castSucc i)) := by
    intro r i
    obtain ⟨cs, hc, -, -⟩ := F.round r
    have := instCoins_fits S P i r.castSucc (hr3 r) (o.states r.castSucc i) ((o.rounds r).coins i)
      (hc i) a
    rwa [hstates] at this
  have hnext : ∀ (r : Fin 3) (i : Fin P.n), st r.succ i = S.prot.recv (S.instParams P a) i r.castSucc
      (st r.castSucc i) (coins r i)
      (fun j : Fin P.n => capped S.prot (S.instParams P a) (if j ∈ C then (ch r).1 j i
        else some ((S.prot.send (S.instParams P a) j r.castSucc (st r.castSucc j) (coins r j)).1 i)))
      (fun j : Fin P.n => capped S.prot (S.instParams P a) (if j ∈ C then (ch r).2 j
        else some (S.prot.send (S.instParams P a) j r.castSucc (st r.castSucc j) (coins r j)).2)) := by
    intro r i
    obtain ⟨cs, -, hpriv, hbc⟩ := F.round r
    have hs : st r.succ i = S.instSt (o.states r.succ i) a := by
      simp only [st]
      rw [if_neg (by simp)]
    have hn : o.states r.succ i = (compiled S Search lam).recv P i r.castSucc (o.states r.castSucc i)
        ((o.rounds r).coins i) (fun j => (o.rounds r).priv j i) (o.rounds r).bcast :=
      congrFun (F.next r) i
    rw [hs, hn, comp_instSt_recv S Search lam P i r.castSucc (hr3 r), hstates]
    have hp : (fun j : Fin P.n => instIn S P a ((o.rounds r).priv j i))
        = fun j : Fin P.n => capped S.prot (S.instParams P a) (if j ∈ C then (ch r).1 j i
          else some ((S.prot.send (S.instParams P a) j r.castSucc (st r.castSucc j) (coins r j)).1 i)) := by
      funext j
      unfold instIn
      congr 1
      by_cases hjC : j ∈ C
      · rw [if_pos hjC]
      · rw [if_neg hjC, hpriv, capped_comp, if_neg hjC, comp_send S Search lam P j _ (hr3 r)]
        simp only [Option.bind_some]
        rw [map_instList_getElem?, hstates]
    have hb : (fun j : Fin P.n => instIn S P a ((o.rounds r).bcast j))
        = fun j : Fin P.n => capped S.prot (S.instParams P a) (if j ∈ C then (ch r).2 j
          else some (S.prot.send (S.instParams P a) j r.castSucc (st r.castSucc j) (coins r j)).2) := by
      funext j
      unfold instIn
      congr 1
      by_cases hjC : j ∈ C
      · rw [if_pos hjC]
      · rw [if_neg hjC, hbc, capped_comp, if_neg hjC, comp_send S Search lam P j _ (hr3 r)]
        simp only [Option.bind_some]
        rw [map_instList_getElem?, hstates]
    exact congrArg₂ (fun (u v : Fin P.n → Option Msg) => S.prot.recv (S.instParams P a) i r.castSucc
      (st r.castSucc i) (coins r i) u v) hp hb
  have hPa : (S.instParams P a).Valid := hP
  obtain ⟨A', B', o', ho', hst⟩ := exists_exec S.prot (S.instParams P a) C xa st coins ch h0 hfit hnext
  have := ((hbtd (S.instParams P a) hPa hAdm C hC xa A' B' o' ho').1 j hj).2.2
  rw [hst] at this
  have e3 : st 3 j = S.instSt (o.states 3 j) a := by simp only [st]; rfl
  have e1 : st 1 j = S.instSt (o.states 1 j) a := by simp only [st]; rfl
  rw [e3, e1] at this
  exact this

/-! ## The deposit encodes the verification vectors -/

theorem deposit_block (P : Params) (j : Fin P.n) (st1 : CSt St Msg Op 𝔼)
    (R : Fin (S.mlen P) → 𝔼) (hR : st1.R = List.ofFn R) :
    ∃ Cv : Fin (S.mlen P) → 𝔼,
      vecOfListE (S.mlen P) (deposit S lam P j st1) = some Cv ∧
      ∀ a : Option (Fin P.n), block (ℓ := S.ℓ P) a (Cv - lam P • R)
        = S.vkey1 (S.instParams P a) j (S.instSt st1 a) := by
  set g : Option (Fin P.n) → List 𝔼 := fun a =>
    List.ofFn (S.vkey1 (S.instParams P a) j (S.instSt st1 a)) with hg
  have hlen : ∀ a, (g a).length = S.ℓ P := fun a => by
    simp only [hg, List.length_ofFn]; rfl
  have hX : ((instList P.n).flatMap g).length = S.mlen P := by
    rw [flatMap_const_length g (S.ℓ P) _ hlen, instList_length]; rfl
  have hD : (deposit S lam P j st1).length = S.mlen P := by
    unfold deposit
    rw [List.length_zipWith, hR, List.length_ofFn]
    exact (congrArg₂ min hX rfl).trans (min_self _)
  refine ⟨fun r => (deposit S lam P j st1).getD r 0, by rw [vecOfListE, if_pos hD], ?_⟩
  intro a
  funext r
  have hr := r.isLt
  have hidx : instPos a * S.ℓ P + (r : ℕ) < S.mlen P := by
    unfold BTD.mlen
    have h1 := instPos_le a
    calc instPos a * S.ℓ P + (r : ℕ) < instPos a * S.ℓ P + S.ℓ P := by omega
      _ = (instPos a + 1) * S.ℓ P := by ring
      _ ≤ (P.n + 1) * S.ℓ P := Nat.mul_le_mul_right _ (by omega)
  unfold block
  rw [dif_pos hidx]
  have hXr : ((instList P.n).flatMap g).getD (instPos a * S.ℓ P + (r : ℕ)) 0
      = S.vkey1 (S.instParams P a) j (S.instSt st1 a) r := by
    rw [flatMap_const_getD g (S.ℓ P) 0 _ hlen _ _ a (instList_getElem? _ a) hr]
    simp only [hg]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (by exact hr)]
    rfl
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hdep : (deposit S lam P j st1).getD (instPos a * S.ℓ P + (r : ℕ)) 0
      = ((instList P.n).flatMap g).getD (instPos a * S.ℓ P + (r : ℕ)) 0
        + lam P * R ⟨instPos a * S.ℓ P + (r : ℕ), hidx⟩ := by
    have h1 : instPos a * S.ℓ P + (r : ℕ) < ((instList P.n).flatMap g).length := by rw [hX]; exact hidx
    have hdd : deposit S lam P j st1
        = List.zipWith (fun x r => x + lam P * r) ((instList P.n).flatMap g) st1.R := rfl
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hdd, List.getElem?_zipWith,
      List.getElem?_eq_getElem h1, hR, List.getElem?_ofFn, dif_pos hidx]
    rfl
  show (deposit S lam P j st1).getD (instPos a * S.ℓ P + (r : ℕ)) 0
      - lam P * R ⟨instPos a * S.ℓ P + (r : ℕ), hidx⟩ = _
  rw [hdep, add_sub_cancel_right, hXr]

theorem block_embed {n ℓ m : ℕ} (hm : m = (n + 1) * ℓ) (a : Option (Fin n)) (x : Fin ℓ → 𝔼) :
    block (ℓ := ℓ) a (embedBlock (m := m) a x) = x := by
  funext r
  have hr := r.isLt
  have h1 := instPos_le a
  have hidx : instPos a * ℓ + (r : ℕ) < m := by
    rw [hm]
    calc instPos a * ℓ + (r : ℕ) < instPos a * ℓ + ℓ := by omega
      _ = (instPos a + 1) * ℓ := by ring
      _ ≤ (n + 1) * ℓ := Nat.mul_le_mul_right _ (by omega)
  unfold block embedBlock
  rw [dif_pos hidx]
  have hd : (instPos a * ℓ + (r : ℕ)) / ℓ = instPos a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < ℓ), Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmod : (instPos a * ℓ + (r : ℕ)) % ℓ = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [dif_pos ⟨hd, by rw [hmod]; exact hr⟩]
  congr 1
  exact Fin.ext hmod

end RoundOptVSS.Supplement.Dev87

namespace RoundOptVSS.Supplement.Dev87

open RoundOptVSS RoundOptVSS.Supplement
open scoped Classical

/-! ## Protocol 9 only searches with keys that are bad where the deposit is -/

section Congr

variable {𝔼 : Type} [Field 𝔼] {n m : ℕ} (lam : 𝔼) (Cdep : Fin n → Option (Fin m → 𝔼))
  (Dm : Fin n → KeyAssign 𝔼 n m → Option (Fin m → 𝔼))
  (S1 S2 : Fin n → Finset (Fin n) → KeyAssign 𝔼 n m → SearchMode → Option (KeyAssign 𝔼 n m))

def Inv (c : KeyAssign 𝔼 n m) : Prop := ∀ j, Cdep j = none → c j = none

variable (hS : ∀ a Z c b, Inv Cdep c → S1 a Z c b = S2 a Z c b)
include hS

theorem closeLoop_congr (c : KeyAssign 𝔼 n m) (hc : Inv Cdep c) :
    ∀ f Z, closeLoop S1 c f Z = closeLoop S2 c f Z := by
  intro f
  induction f with
  | zero => intro Z; rfl
  | succ f ih =>
    intro Z
    simp only [closeLoop]
    have : (fun a => decide (a ∉ Z ∧ (S1 a Z c .rej).isSome))
        = (fun a => decide (a ∉ Z ∧ (S2 a Z c .rej).isSome)) := by
      funext a; rw [hS a Z c _ hc]
    rw [this]
    split
    · exact ih _
    · rfl

theorem recoverStep_congr (Z : Finset (Fin n)) (s : Finset (Fin n) × KeyAssign 𝔼 n m)
    (hs : Inv Cdep s.2) (a : Fin n) :
    recoverStep lam Cdep Dm S1 Z s a = recoverStep lam Cdep Dm S2 Z s a ∧
      Inv Cdep (recoverStep lam Cdep Dm S1 Z s a).2 := by
  have e : recoverStep lam Cdep Dm S1 Z s a = recoverStep lam Cdep Dm S2 Z s a := by
    unfold recoverStep
    rw [hS a Z s.2 _ hs]
  refine ⟨e, ?_⟩
  unfold recoverStep
  split
  · split
    · intro j hj
      show Function.update s.2 a _ j = none
      by_cases h : j = a
      · subst h
        rw [Function.update_self, hj]
        rfl
      · rw [Function.update_of_ne h]
        exact hs j hj
    · exact hs
  · exact hs

theorem recoverAll_congr (Z : Finset (Fin n)) (s : Finset (Fin n) × KeyAssign 𝔼 n m)
    (hs : Inv Cdep s.2) :
    recoverAll lam Cdep Dm S1 Z s = recoverAll lam Cdep Dm S2 Z s ∧
      Inv Cdep (recoverAll lam Cdep Dm S1 Z s).2 := by
  unfold recoverAll
  generalize ((List.finRange n).filter fun a => decide (a ∈ s.1)) = l
  induction l generalizing s with
  | nil => exact ⟨rfl, hs⟩
  | cons a l ih =>
    simp only [List.foldl_cons]
    obtain ⟨e, hi⟩ := recoverStep_congr lam Cdep Dm S1 S2 hS Z s hs a
    rw [← e]
    exact ih _ hi

theorem p9Loop_congr : ∀ f (s : Finset (Fin n) × KeyAssign 𝔼 n m), Inv Cdep s.2 →
    p9Loop lam Cdep Dm S1 f s = p9Loop lam Cdep Dm S2 f s := by
  intro f
  induction f with
  | zero =>
    intro s hs
    simp only [p9Loop]
    rw [closeLoop_congr Cdep S1 S2 hS _ hs]
  | succ f ih =>
    intro s hs
    simp only [p9Loop]
    rw [closeLoop_congr Cdep S1 S2 hS _ hs]
    obtain ⟨e, hi⟩ := recoverAll_congr lam Cdep Dm S1 S2 hS
      (closeLoop S2 s.2 (n + 1) s.1) s hs
    rw [← e]
    split
    · rfl
    · exact ih _ hi

theorem protocol9_congr (Rhat : Fin n → Option (Fin m → 𝔼)) :
    protocol9Assign lam Cdep Dm S1 Rhat = protocol9Assign lam Cdep Dm S2 Rhat := by
  unfold protocol9Assign
  refine p9Loop_congr lam Cdep Dm S1 S2 hS _ _ ?_
  intro j hj
  simp only [p9Init]
  split
  · rw [hj]; rfl
  · rfl

end Congr

theorem lfp_unique {n : ℕ} (Φ : Finset (Fin n) → Finset (Fin n)) (Z Z' : Finset (Fin n))
    (h : IsLeastFixedPoint Φ Z) (h' : IsLeastFixedPoint Φ Z') : Z = Z' :=
  Finset.Subset.antisymm (h.2 _ h'.1) (h'.2 _ h.1)

/-! ## Correctness and commitment -/

section Main

variable {Msg St Op 𝔼 : Type} [Field 𝔼] [Fintype 𝔼]
variable (S : BTD 𝔼 Msg St Op) (Search : SearchFn S) (lam : Params → 𝔼)

/-- The states of an honest party, replayed from the honest view. -/
noncomputable def replay (P : Params) (C : Finset (Fin P.n))
    (V : HonestView P C (CMsg Msg Op 𝔼) 𝔼) (i : {i : Fin P.n // i ∉ C}) : CSt St Msg Op 𝔼 :=
  let s0 := (compiled S Search lam).init P i.1 (V i).1
  let s1 := (compiled S Search lam).recv P i.1 0 s0 ((V i).2.1 0) ((V i).2.2.1 0) ((V i).2.2.2 0)
  let s2 := (compiled S Search lam).recv P i.1 1 s1 ((V i).2.1 1) ((V i).2.2.1 1) ((V i).2.2.2 1)
  (compiled S Search lam).recv P i.1 2 s2 ((V i).2.1 2) ((V i).2.2.1 2) ((V i).2.2.2 2)

theorem replay_eq (P : Params) (C : Finset (Fin P.n)) (x : Fin P.h → 𝔼) {σ : Type}
    (o : ShareOutcome P (CMsg Msg Op 𝔼) (CSt St Msg Op 𝔼) 𝔼 σ)
    (F : ShareFacts (compiled S Search lam) P C x o) (i : {i : Fin P.n // i ∉ C}) :
    replay S Search lam P C (o.view (C := C)) i = o.states 3 i.1 := by
  have n0 := congrFun (F.next 0) i.1
  have n1 := congrFun (F.next 1) i.1
  have n2 := congrFun (F.next 2) i.1
  have s0 : o.states 0 i.1 = (compiled S Search lam).init P i.1 (o.inputs i.1) := by
    rw [F.st0, F.inputs]
  unfold replay ShareOutcome.view
  dsimp only
  rw [← s0]
  change (compiled S Search lam).recv P i.1 2 ((compiled S Search lam).recv P i.1 1
    ((compiled S Search lam).recv P i.1 0 (o.states 0 i.1) _ _ _) _ _ _) _ _ _ = _
  rw [show (compiled S Search lam).recv P i.1 0 (o.states 0 i.1) ((o.rounds 0).coins i.1)
      (fun j => (o.rounds 0).priv j i.1) (o.rounds 0).bcast = o.states 1 i.1 from n0.symm]
  rw [show (compiled S Search lam).recv P i.1 1 (o.states 1 i.1) ((o.rounds 1).coins i.1)
      (fun j => (o.rounds 1).priv j i.1) (o.rounds 1).bcast = o.states 2 i.1 from n1.symm]
  exact n2.symm

variable (𝔽 : Type) [Field 𝔽] [Algebra 𝔽 𝔼]

theorem correct_commit (AdmK : Params → Prop) (hbtd : IsBTDOn AdmK S)
    (hsearch : IsExactSearchOn AdmK S Search) (ε : Params → ℝ≥0∞)
    (hgood : CompGood S Search lam (compAdm 𝔽 S AdmK lam) ε) :
    VSSCorrectCommitOn (compAdm 𝔽 S AdmK lam) (compiled S Search lam) ε := by
  intro P hP hAdm C hC x A
  obtain ⟨ρ0, ρm, hE⟩ := hgood P hP hAdm C hC x A
  have hAdmI : ∀ a : Option (Fin P.n), AdmK (S.instParams P a) := by
    intro a
    cases a with
    | none => exact hAdm.1
    | some b => exact hAdm.2.1 b
  -- an honest party
  have hex : ∃ i, i ∉ C := by
    by_contra h
    push_neg at h
    have : C = Finset.univ := Finset.eq_univ_iff_forall.2 h
    rw [this, Finset.card_univ, Fintype.card_fin] at hC
    have := hP
    unfold Params.Valid at this
    omega
  obtain ⟨i0, hi0⟩ := hex
  -- data read from the view
  let vbc : HonestView P C (CMsg Msg Op 𝔼) 𝔼 → Fin P.n → Option (CMsg Msg Op 𝔼) :=
    fun V j => (V ⟨i0, hi0⟩).2.2.2 1 j
  let vCdep : HonestView P C (CMsg Msg Op 𝔼) 𝔼 → Fin P.n → Option (Fin (S.mlen P) → 𝔼) :=
    fun V j => (vbc V j).bind fun cm => vecOfListE (S.mlen P) cm.dep
  let vc : HonestView P C (CMsg Msg Op 𝔼) 𝔼 → KeyAssign 𝔼 P.n (S.mlen P) :=
    fun V j => keyOf (lam P) (vCdep V j) (some (ρm j V))
  let vτ : HonestView P C (CMsg Msg Op 𝔼) 𝔼 → Option (Fin P.n) → Fin P.n → Option Op :=
    fun V a j => if h : j ∉ C then
      some (S.opening (S.instParams P a) j (S.instSt (replay S Search lam P C V ⟨j, h⟩) a))
      else none
  let vDm : HonestView P C (CMsg Msg Op 𝔼) 𝔼 → Fin P.n → (Fin P.n → Option Op) →
      KeyAssign 𝔼 P.n (S.mlen P) → Option (Fin (S.mlen P) → 𝔼) :=
    fun V a τa k => S.Out (maskParams P (S.mlen P) a) i0
      (S.instSt (replay S Search lam P C V ⟨i0, hi0⟩) (some a))
      (fun j => (k j).map (block (ℓ := S.ℓ P) (some a))) τa
  let vD0 : HonestView P C (CMsg Msg Op 𝔼) 𝔼 → KeyAssign 𝔼 P.n (S.mlen P) → Option (Fin P.h → 𝔼) :=
    fun V k => S.Out P i0 (S.instSt (n := P.n) (replay S Search lam P C V ⟨i0, hi0⟩) none)
      (fun j => (k j).map (block (ℓ := S.ℓ P) (none : Option (Fin P.n)))) (vτ V none)
  let vZ : HonestView P C (CMsg Msg Op 𝔼) 𝔼 → Finset (Fin P.n) := fun V =>
    if h : ∃ Z, IsLeastFixedPoint (Phi (vCdep V) (vc V) (fun a => vDm V a (vτ V (some a)))) Z
    then h.choose else ∅
  let ρ : HonestView P C (CMsg Msg Op 𝔼) 𝔼 → Option (Fin P.h → 𝔼) := fun V =>
    if vD0 V (starOf (vZ V) (vc V)) = none then none else some (ρ0 V)
  refine ⟨ρ, fun B => ?_⟩
  have key : ∀ o ∈ (exec (compiled S Search lam) P C x A B).support,
      o ∈ {o | KUEvent S P C (fun j => S.instSt (n := P.n) (o.share.states 3 j) none)
              (ρ0 (Outcome.view (C := C) o)) x (compOpenings o.recon.bcast none) ∧
            ∀ b : Fin P.n, KUEvent S (maskParams P (S.mlen P) b) C
              (fun j => S.instSt (n := P.n) (o.share.states 3 j) (some b))
              (ρm b (Outcome.view (C := C) o)) (maskOf (o.share.states 3 b))
              (compOpenings o.recon.bcast (some b))} →
      (∀ i, i ∉ C → o.out i = ρ (Outcome.view (C := C) o)) ∧
        (P.dealer ∉ C → ρ (Outcome.view (C := C) o) = some x) := by
    intro o ho hgo
    obtain ⟨F, ⟨cs, -, hbc3⟩, hout⟩ := exec_facts _ _ _ _ _ _ _ ho
    have CF := compFacts S Search lam P C x o.share F
    obtain ⟨hE0, hEm⟩ := hgo
    set V := Outcome.view (C := C) o with hV
    have hrep : ∀ i : {i : Fin P.n // i ∉ C}, replay S Search lam P C V i = o.share.states 3 i.1 :=
      fun i => replay_eq S Search lam P C x o.share F i
    -- the honest reconstruction broadcast
    have hrecon : ∀ j, j ∉ C → o.recon.bcast j = some ⟨[], [],
        (instList P.n).map fun a => S.opening (S.instParams P a) j (S.instSt (o.share.states 3 j) a),
        (o.share.states 3 j).R⟩ := by
      intro j hj
      rw [hbc3, capped_comp, if_neg hj]
      have : ¬ (3 : Fin 4).val < 3 := by decide
      simp only [compiled, this, if_false]
    have hopen : ∀ (a : Option (Fin P.n)) j, j ∉ C → compOpenings o.recon.bcast a j
        = some (S.opening (S.instParams P a) j (S.instSt (o.share.states 3 j) a)) := by
      intro a j hj
      unfold compOpenings
      rw [hrecon j hj]
      exact map_instList_getElem? P.n
        (fun a => S.opening (S.instParams P a) j (S.instSt (o.share.states 3 j) a)) a
    have hvτ : ∀ (a : Option (Fin P.n)) j, j ∉ C → vτ V a j = compOpenings o.recon.bcast a j := by
      intro a j hj
      rw [hopen a j hj]
      simp only [vτ]
      rw [dif_pos hj, hrep]
    -- honest masks are the committed values
    have hmask : ∀ b, b ∉ C → ρm b V = drawnMask S P ((o.share.rounds 0).coins b) := by
      intro b hb
      have hx : maskOf (m := S.mlen P) (o.share.states 3 b)
          = drawnMask S P ((o.share.rounds 0).coins b) := by
        funext k
        unfold maskOf
        rw [CF.R 3 (by decide)]
        simp [List.getD_eq_getElem?_getD]
      obtain ⟨⟨v, hv, hall, hd⟩, -⟩ := hEm b
        (fun j => some (S.vkey (maskParams P (S.mlen P) b) j
          (S.instSt (n := P.n) (o.share.states 3 j) (some b))))
        (fun _ _ => rfl)
      have h1 : v = some (maskOf (o.share.states 3 b)) := hd hb
      rcases hv with h | h
      · rw [h] at h1; exact absurd h1 (by simp)
      · rw [h1] at h
        rw [← hx]
        exact (Option.some.inj h).symm
    -- the deposits
    have hCdep : ∀ j, vCdep V j = ((o.share.rounds 1).bcast j).bind
        fun cm => vecOfListE (S.mlen P) cm.dep := fun _ => rfl
    have hkey : ∀ j, j ∉ C → ∀ a : Option (Fin P.n),
        (vc V j).map (block (ℓ := S.ℓ P) a)
          = some (S.vkey (S.instParams P a) j (S.instSt (o.share.states 3 j) a)) := by
      intro j hj a
      obtain ⟨cs1, -, -, hbc1⟩ := F.round 1
      have hb1 : (o.share.rounds 1).bcast j = some ((compiled S Search lam).send P j 1
          (o.share.states 1 j) ((o.share.rounds 1).coins j)).2 := by
        rw [hbc1, capped_comp, if_neg hj]
        rfl
      have h13 : (1 : Fin 4).val < 3 := by decide
      have hR1 := CF.R 1 (by decide) j
      obtain ⟨Cv, hCv, hblk⟩ := deposit_block S lam P j (o.share.states 1 j) _ hR1
      have hc : vCdep V j = some Cv := by
        rw [hCdep, hb1, comp_send S Search lam P j 1 h13]
        simp only [Option.bind_some]
        rw [← hCv]
        rfl
      simp only [vc]
      rw [hc, hmask j hj]
      show some (block (ℓ := S.ℓ P) a (Cv - lam P • drawnMask S P ((o.share.rounds 0).coins j))) = _
      rw [hblk a, vkey_eq S Search lam AdmK hbtd P hP C hC x o.share F a (hAdmI a) j hj]
      rfl
    -- the actual data of Protocol 9
    let Dm : Fin P.n → Fin P.n → (Fin P.n → Option Op) →
        KeyAssign 𝔼 P.n (S.mlen P) → Option (Fin (S.mlen P) → 𝔼) :=
      fun i a τa k => S.Out (maskParams P (S.mlen P) a) i
        (S.instSt (o.share.states 3 i) (some a))
        (fun j => (k j).map (block (ℓ := S.ℓ P) (some a))) τa
    let Bbad : Finset (Fin P.n) := Finset.univ.filter fun j => vCdep V j = none
    let Srch0 : Fin P.n → Fin P.n → (Fin P.n → Option Op) → Finset (Fin P.n) →
        KeyAssign 𝔼 P.n (S.mlen P) → SearchMode → Option (KeyAssign 𝔼 P.n (S.mlen P)) :=
      fun i a τa Z c mode =>
        (Search (maskParams P (S.mlen P) a) i (S.instSt (o.share.states 3 i) (some a)) τa (Z \ Bbad)
            (fun j => if j ∈ Bbad then none else (c j).map (block (ℓ := S.ℓ P) (some a))) mode).map
          fun kt j => if j ∉ Z then c j else if j ∈ Bbad then none
            else (kt j).map (embedBlock (ℓ := S.ℓ P) (m := S.mlen P) (some a))
    let Srch : Fin P.n → Fin P.n → (Fin P.n → Option Op) → Finset (Fin P.n) →
        KeyAssign 𝔼 P.n (S.mlen P) → SearchMode → Option (KeyAssign 𝔼 P.n (S.mlen P)) :=
      fun i a τa Z c mode =>
        if ∀ j, j ∉ Z → vCdep V j = none → c j = none then Srch0 i a τa Z c mode else none
    let τ : Fin P.n → Fin P.n → Option Op := fun a => compOpenings o.recon.bcast (some a)
    let D0 : Fin P.n → (Fin P.n → Option Op) → KeyAssign 𝔼 P.n (S.mlen P) → Option (Fin P.h → 𝔼) :=
      fun i τ0' k => S.Out P i (S.instSt (n := P.n) (o.share.states 3 i) none)
        (fun j => (k j).map (block (ℓ := S.ℓ P) (none : Option (Fin P.n)))) τ0'
    have hS : ∀ i a τa Z c b,
        (∀ k, Srch i a τa Z c b = some k →
          k ∈ KSet (vCdep V) Z c ∧ (Dm i a τa k = none ↔ b = SearchMode.rej)) ∧
        (Srch i a τa Z c b = none →
          ∀ k ∈ KSet (vCdep V) Z c, ¬ (Dm i a τa k = none ↔ b = SearchMode.rej)) := by
      intro i a τa Z c b
      have hex := hsearch (maskParams P (S.mlen P) a) hP (hAdm.2.1 a) i
        (S.instSt (o.share.states 3 i) (some a)) τa (Z \ Bbad)
        (fun j => if j ∈ Bbad then none else (c j).map (block (ℓ := S.ℓ P) (some a))) b
      have hB : ∀ j, j ∈ Bbad ↔ vCdep V j = none := fun j => by simp [Bbad]
      constructor
      · intro k hk
        simp only [Srch] at hk
        split at hk
        case isFalse => exact absurd hk (by simp)
        case isTrue hg =>
          simp only [Srch0, Option.map_eq_some_iff] at hk
          obtain ⟨kt, hkt, rfl⟩ := hk
          obtain ⟨hm1, hm2⟩ := hex.1 kt hkt
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro j hj
            have hjB : j ∈ Bbad := (hB j).2 hj
            by_cases hjZ : j ∈ Z
            · simp [hjZ, hjB]
            · simp only [hjZ, not_false_eq_true, if_true]
              exact hg j hjZ hj
          · intro j hj
            simp only [hj, not_false_eq_true, if_true]
          · have hkeys : (fun j => (if j ∉ Z then c j else if j ∈ Bbad then none
                else (kt j).map (embedBlock (ℓ := S.ℓ P) (m := S.mlen P) (some a))).map
                  (block (ℓ := S.ℓ P) (some a))) = kt := by
              funext j
              by_cases hjZ : j ∈ Z
              · rw [if_neg (not_not.2 hjZ)]
                by_cases hjB : j ∈ Bbad
                · rw [if_pos hjB]
                  have := hm1 j (fun h => (Finset.mem_sdiff.1 h).2 hjB)
                  beta_reduce at this
                  split at this
                  · exact this.symm
                  · exact absurd hjB ‹_›
                · rw [if_neg hjB]
                  have : ∀ y : Fin (S.ℓ P) → 𝔼, block (ℓ := S.ℓ P) (some a)
                      (embedBlock (m := S.mlen P) (some a) y) = y :=
                    fun y => block_embed rfl (some a) y
                  cases h : kt j with
                  | none => rfl
                  | some y => exact congrArg some (this y)
              · rw [if_pos hjZ]
                have := hm1 j (fun h => hjZ (Finset.mem_sdiff.1 h).1)
                by_cases hjB : j ∈ Bbad
                · rw [hg j hjZ ((hB j).1 hjB)]
                  beta_reduce at this
                  split at this
                  · exact this.symm
                  · exact absurd hjB ‹_›
                · beta_reduce at this
                  split at this
                  · exact absurd ‹_› hjB
                  · exact this.symm
            have key2 : (S.Out (maskParams P (S.mlen P) a) i (S.instSt (o.share.states 3 i) (some a))
                kt τa = none ↔ b = SearchMode.rej) := by
              cases b with
              | rej => exact ⟨fun _ => rfl, fun _ => hm2⟩
              | acc => exact ⟨fun h => absurd h hm2, fun h => by cases h⟩
            simp only [Dm]
            have e := congrArg (fun K => (S.Out (maskParams P (S.mlen P) a) i
              (S.instSt (o.share.states 3 i) (some a)) K τa = none ↔ b = SearchMode.rej)) hkeys
            exact e.mpr key2
      · intro hnone k hk hiff
        have hg : ∀ j, j ∉ Z → vCdep V j = none → c j = none := by
          intro j hj hjn
          rw [← hk.2 j hj]
          exact hk.1 j hjn
        simp only [Srch] at hnone
        rw [if_pos hg] at hnone
        simp only [Srch0, Option.map_eq_none_iff] at hnone
        apply hex.2.1 hnone
        refine ⟨fun j => (k j).map (block (ℓ := S.ℓ P) (some a)), ?_, ?_⟩
        · intro j hj
          show (k j).map (block (ℓ := S.ℓ P) (some a))
            = if j ∈ Bbad then none else (c j).map (block (ℓ := S.ℓ P) (some a))
          by_cases hjB : j ∈ Bbad
          · rw [if_pos hjB, hk.1 j ((hB j).1 hjB)]
            rfl
          · rw [if_neg hjB, hk.2 j (fun h => hj (Finset.mem_sdiff.2 ⟨h, hjB⟩))]
        · cases b with
          | rej => exact hiff.2 rfl
          | acc => exact fun h => by cases hiff.1 h
    have hcons : ∀ (a : Option (Fin P.n)) (k : KeyAssign 𝔼 P.n (S.mlen P)),
        (∀ j, j ∉ C → k j = keyOf (lam P) (vCdep V j) (some (ρm j V))) →
        ∀ j, j ∉ C → (k j).map (block (ℓ := S.ℓ P) a)
          = some (S.vkey (S.instParams P a) j (S.instSt (o.share.states 3 j) a)) := by
      intro a k hk j hj
      rw [hk j hj]
      exact hkey j hj a
    have ha : ∀ a (k : KeyAssign 𝔼 P.n (S.mlen P)),
        (∀ j, j ∉ C → k j = keyOf (lam P) (vCdep V j) (some (ρm j V))) →
        (∀ i, i ∉ C → Dm i a (τ a) k = none) ∨ (∀ i, i ∉ C → Dm i a (τ a) k = some (ρm a V)) := by
      intro a k hk
      obtain ⟨⟨v, hv, hall, -⟩, -⟩ := hEm a
        (fun j => (k j).map (block (ℓ := S.ℓ P) (some a))) (fun j hj => hcons (some a) k hk j hj)
      rcases hv with rfl | rfl
      · exact Or.inl fun i hi => hall i hi
      · exact Or.inr fun i hi => hall i hi
    have hcorr : ∀ a, a ∉ C → ∀ k : KeyAssign 𝔼 P.n (S.mlen P),
        (∀ j, j ∉ C → k j = keyOf (lam P) (vCdep V j) (some (ρm j V))) →
        ∀ i, i ∉ C → Dm i a (τ a) k = some (ρm a V) := by
      intro a haC k hk i hi
      obtain ⟨⟨v, hv, hall, hd⟩, -⟩ := hEm a
        (fun j => (k j).map (block (ℓ := S.ℓ P) (some a))) (fun j hj => hcons (some a) k hk j hj)
      have h1 : v = some (maskOf (o.share.states 3 a)) := hd haC
      rcases hv with h | h
      · rw [h] at h1; exact absurd h1 (by simp)
      · exact (hall i hi).trans h
    have hb : ∀ a i, i ∉ C → ∀ k : KeyAssign 𝔼 P.n (S.mlen P),
        (∀ j, j ∉ C → k j = keyOf (lam P) (vCdep V j) (some (ρm j V))) →
        ∀ τ₁ τ₂ : Fin P.n → Option Op, (∀ j, j ∉ C → τ₁ j = τ a j) → (∀ j, j ∉ C → τ₂ j = τ a j) →
          (Dm i a τ₁ k = none ↔ Dm i a τ₂ k = none) := by
      intro a i hi k hk τ₁ τ₂ h1 h2
      obtain ⟨-, hbb⟩ := hEm a
        (fun j => (k j).map (block (ℓ := S.ℓ P) (some a))) (fun j hj => hcons (some a) k hk j hj)
      exact hbb i hi τ₁ τ₂ (fun j hj => (h1 j hj).trans (hopen (some a) j hj))
        (fun j hj => (h2 j hj).trans (hopen (some a) j hj))
    have ha0 : ∀ k : KeyAssign 𝔼 P.n (S.mlen P),
        (∀ j, j ∉ C → k j = keyOf (lam P) (vCdep V j) (some (ρm j V))) →
        (∀ i, i ∉ C → D0 i (compOpenings o.recon.bcast none) k = none) ∨
          (∀ i, i ∉ C → D0 i (compOpenings o.recon.bcast none) k = some (ρ0 V)) := by
      intro k hk
      obtain ⟨⟨v, hv, hall, -⟩, -⟩ := hE0
        (fun j => (k j).map (block (ℓ := S.ℓ P) (none : Option (Fin P.n))))
        (fun j hj => hcons none k hk j hj)
      rcases hv with rfl | rfl
      · exact Or.inl fun i hi => hall i hi
      · exact Or.inr fun i hi => hall i hi
    have hcorr0 : P.dealer ∉ C → ∀ k : KeyAssign 𝔼 P.n (S.mlen P),
        (∀ j, j ∉ C → k j = keyOf (lam P) (vCdep V j) (some (ρm j V))) →
        ∀ i, i ∉ C → D0 i (compOpenings o.recon.bcast none) k = some x := by
      intro hd k hk i hi
      obtain ⟨⟨v, -, hall, hdv⟩, -⟩ := hE0
        (fun j => (k j).map (block (ℓ := S.ℓ P) (none : Option (Fin P.n))))
        (fun j hj => hcons none k hk j hj)
      rw [← hdv hd]; exact hall i hi
    have hb0 : ∀ i, i ∉ C → ∀ k : KeyAssign 𝔼 P.n (S.mlen P),
        (∀ j, j ∉ C → k j = keyOf (lam P) (vCdep V j) (some (ρm j V))) →
        ∀ τ₁ τ₂ : Fin P.n → Option Op, (∀ j, j ∉ C → τ₁ j = compOpenings o.recon.bcast none j) →
          (∀ j, j ∉ C → τ₂ j = compOpenings o.recon.bcast none j) →
          (D0 i τ₁ k = none ↔ D0 i τ₂ k = none) := by
      intro i hi k hk τ₁ τ₂ h1 h2
      obtain ⟨-, hbb⟩ := hE0
        (fun j => (k j).map (block (ℓ := S.ℓ P) (none : Option (Fin P.n))))
        (fun j hj => hcons none k hk j hj)
      exact hbb i hi τ₁ τ₂ (fun j hj => (h1 j hj).trans (hopen none j hj))
        (fun j hj => (h2 j hj).trans (hopen none j hj))
    obtain ⟨Z0, -, hlfp, sStar, hs1, hs2, hs3, hs4⟩ :=
      RoundOptVSS.lemma_8_5_8_6 (h := P.h) C P.dealer (lam P) (vCdep V) (fun j => ρm j V) Dm Srch τ
        D0 (compOpenings o.recon.bcast none) (ρ0 V) x hS ha hcorr hb ha0 hcorr0 hb0
    -- the view-defined value equals `sStar`
    have hZ : vZ V = Z0 := by
      have hDm : (fun a => vDm V a (vτ V (some a))) = fun a => Dm i0 a (vτ V (some a)) := by
        funext a k
        simp only [vDm, Dm]
        rw [hrep]
      have h0 := hlfp i0 hi0 (fun a => vτ V (some a)) (fun a j hj => hvτ (some a) j hj)
      change IsLeastFixedPoint (Phi (vCdep V) (vc V) _) Z0 at h0
      rw [← hDm] at h0
      have hex : ∃ Z, IsLeastFixedPoint (Phi (vCdep V) (vc V)
          (fun a => vDm V a (vτ V (some a)))) Z := ⟨Z0, h0⟩
      have e : vZ V = hex.choose := dif_pos hex
      rw [e]
      exact lfp_unique _ _ _ hex.choose_spec h0
    have hρ : ρ V = sStar := by
      have hD : vD0 V (starOf (vZ V) (vc V)) = D0 i0 (vτ V none) (starOf Z0 (vc V)) := by
        simp only [vD0, D0]
        rw [hZ, hrep]
      have h2 : sStar = none ↔ D0 i0 (vτ V none) (starOf Z0 (vc V)) = none :=
        hs2 i0 hi0 (vτ V none) (fun j hj => hvτ none j hj)
      simp only [ρ]
      rw [hD]
      split
      · next h => exact (h2.2 h).symm
      · next h =>
        rcases hs1 with h' | h'
        · exact absurd (h2.1 h') h
        · exact h'.symm
    refine ⟨fun i hi => ?_, fun hd => by rw [hρ]; exact hs4 hd⟩
    rw [hρ]
    -- the output of an honest party
    set fin := (compiled S Search lam).recv P i 3 (o.share.states 3 i) (o.recon.coins i)
      (fun j => o.recon.priv j i) o.recon.bcast with hfin
    have h33 : ¬ (3 : Fin 4).val < 3 := by decide
    have hfin' : fin = { o.share.states 3 i with recon := List.ofFn o.recon.bcast } := by
      simp only [hfin, compiled, h33, if_false]
    let Rhat : Fin P.n → Option (Fin (S.mlen P) → 𝔼) := fun j =>
      (o.recon.bcast j).bind fun cm => vecOfListE (S.mlen P) cm.mask
    have hRhat : ∀ j, j ∉ C → Rhat j = some (ρm j V) := by
      intro j hj
      simp only [Rhat]
      rw [hrecon j hj]
      simp only [Option.bind_some]
      rw [CF.R 3 (by decide), hmask j hj, vecOfListE, if_pos (by simp)]
      congr 1
      funext k
      simp [List.getD_eq_getElem?_getD]
    have hcongr : protocol9Assign (lam P) (vCdep V) (fun a => Dm i a (τ a))
          (fun a => Srch i a (τ a)) Rhat
        = protocol9Assign (lam P) (vCdep V) (fun a => Dm i a (τ a))
          (fun a => Srch0 i a (τ a)) Rhat := by
      refine protocol9_congr _ _ _ _ _ ?_ _
      intro a Z c b hc
      simp only [Srch]
      rw [if_pos (fun j _ h => hc j h)]
    have hsi := hs3 i hi Rhat hRhat
    rw [hcongr] at hsi
    have hrec : ∀ j : Fin P.n, (List.ofFn o.recon.bcast).getD j none = o.recon.bcast j := by
      intro j; simp [List.getD_eq_getElem?_getD]
    have hdep : ∀ j : Fin P.n, ((o.share.states 3 i).dep.getD j none).bind
        (vecOfListE (S.mlen P)) = vCdep V j := by
      intro j
      rw [CF.dep, hCdep]
      have : (List.ofFn fun j => ((o.share.rounds 1).bcast j).map CMsg.dep).getD j none
          = ((o.share.rounds 1).bcast j).map CMsg.dep := by
        simp [List.getD_eq_getElem?_getD]
      rw [this, Option.bind_map]
      rfl
    have hinst : ∀ a : Option (Fin P.n), S.instSt fin a = S.instSt (o.share.states 3 i) a := by
      intro a; rw [hfin']; rfl
    have houtp : protocol9Output S Search lam P i fin
        = D0 i (compOpenings o.recon.bcast none)
          (protocol9Assign (lam P) (vCdep V) (fun a => Dm i a (τ a))
            (fun a => Srch0 i a (τ a)) Rhat) := by
      have hlen : fin.inst.length = P.n + 1 := by rw [hfin']; exact CF.len i
      have hdep' : (fun j : Fin P.n => (fin.dep.getD j none).bind (vecOfListE (S.mlen P)))
          = vCdep V := by
        funext j; rw [hfin']; exact hdep j
      have hR' : (fun j : Fin P.n => (fin.recon.getD j none).bind
          fun cm => vecOfListE (S.mlen P) cm.mask) = Rhat := by
        funext j; rw [hfin']; simp only [Rhat]; rw [hrec]
      have hτ' : (fun (a : Option (Fin P.n)) (j : Fin P.n) => (fin.recon.getD j none).bind
          fun cm => cm.opens[instPos a]?) = fun a => compOpenings o.recon.bcast a := by
        funext a j; rw [hfin']; unfold compOpenings; simp only []; rw [hrec]
      have hBb : (Finset.univ.filter fun j : Fin P.n =>
          (fin.dep.getD j none).bind (vecOfListE (S.mlen P)) = none) = Bbad := by
        apply Finset.filter_congr
        intro j _
        rw [show (fin.dep.getD j none).bind (vecOfListE (S.mlen P)) = vCdep V j from
          congrFun hdep' j]
      unfold protocol9Output
      dsimp only
      rw [if_pos hlen]
      simp only [hBb, hdep', hR', hinst]
      simp only [fun a j => congrFun (congrFun hτ' a) j]
      rfl
    rw [hout i]
    show protocol9Output S Search lam P i fin = sStar
    rw [houtp]
    exact hsi
  have hmono : ∀ T : Set (Outcome P (CMsg Msg Op 𝔼) (CSt St Msg Op 𝔼) 𝔼 A.σ),
      (∀ o ∈ (exec (compiled S Search lam) P C x A B).support,
        o ∈ {o | KUEvent S P C (fun j => S.instSt (n := P.n) (o.share.states 3 j) none)
              (ρ0 (Outcome.view (C := C) o)) x (compOpenings o.recon.bcast none) ∧
            ∀ b : Fin P.n, KUEvent S (maskParams P (S.mlen P) b) C
              (fun j => S.instSt (n := P.n) (o.share.states 3 j) (some b))
              (ρm b (Outcome.view (C := C) o)) (maskOf (o.share.states 3 b))
              (compOpenings o.recon.bcast (some b))} → o ∈ T) →
      1 - ε P ≤ (exec (compiled S Search lam) P C x A B).toOuterMeasure T := by
    intro T hT
    refine le_trans (hE B) (PMF.toOuterMeasure_mono _ ?_)
    intro o ho
    exact hT o ho.2 ho.1
  constructor
  · intro hd
    refine hmono _ fun o ho hg => ?_
    obtain ⟨h1, h2⟩ := key o ho hg
    exact ⟨h2 hd, fun i hi => (h1 i hi).trans (h2 hd)⟩
  · refine hmono _ fun o ho hg => ?_
    exact (key o ho hg).1

end Main

end RoundOptVSS.Supplement.Dev87
end

section
open scoped ENNReal

namespace RoundOptVSS

namespace Supplement

theorem chk_theorem_8_7 (p : Polynomial ℕ) :
    ∃ p' : Polynomial ℕ,
      ∀ (𝔽 𝔼 : Type) [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]
        (Msg St Op : Type) (S : BTD 𝔼 Msg St Op) (L : BTDLayout 𝔼 Msg St Op) (Search : SearchFn S)
        (AdmK : Params → Prop) (εK : Params → ℝ≥0∞),
        IsWSSOn AdmK S.prot εK → IsBTDOn AdmK S → IsExactSearchOn AdmK S Search →
        ∀ (cOut cSearch : Program),
        OutComputed 𝔽 AdmK S L (fun P => P.n + P.κ + P.h + S.ℓ P) p cOut →
        SearchComputed 𝔽 AdmK S L Search (fun P => P.n + P.κ + P.h + S.ℓ P) p cSearch →
        ∀ (lam : Params → 𝔼) (ε : Params → ℝ≥0∞),
        CompGood S Search lam (compAdm 𝔽 S AdmK lam) ε →
        VSSCorrectCommitOn (compAdm 𝔽 S AdmK lam) (compiled S Search lam) ε ∧
        (∃ code : Program,
          LocalComputation 𝔽 (compAdm 𝔽 S AdmK lam) (compLayout S L lam) (compiled S Search lam)
            (fun P => P.n + P.κ + P.h + S.ℓ P) p' code) ∧
        (PerfectPrivateOn (compAdm 𝔽 S AdmK lam) (compiled S Search lam) →
          IsVSSOn (compAdm 𝔽 S AdmK lam) (compiled S Search lam) ε) := by
  obtain ⟨p', hp'⟩ := theorem_8_7_localComputation p
  refine ⟨p', ?_⟩
  intro 𝔽 𝔼 _ _ _ _ _ Msg St Op S L Search AdmK εK _ hbtd hsearch cOut cSearch hOut hSearch lam ε hgood
  have hcc := Dev87.correct_commit S Search lam 𝔽 AdmK hbtd hsearch ε hgood
  exact ⟨hcc, hp' 𝔽 𝔼 Msg St Op S L Search AdmK cOut cSearch hOut hSearch lam,
    fun hpriv => ⟨hcc, hpriv⟩⟩

end Supplement

end RoundOptVSS
end

theorem solution : type_of% @RoundOptVSS.Supplement.chk_theorem_8_7 := @RoundOptVSS.Supplement.chk_theorem_8_7
