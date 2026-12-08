-- Prove2me | solution 1 for CellProbeTree.Matching.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T01:56:32.352531+00:00
-- url     : https://prove2.me/submissions/a524aa80-695a-4ac1-b6e9-08491068e116

import Mathlib
import Definitions.hex_d8.hex_f4.Def_CellProbeTree_Matching_LRBlock

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace CPT41
open CellProbeTree.Matching DyckStep

/-- Read a word up to the first unmatched `D` (at depth `d`). -/
def tb : ℕ → List DyckStep → Option (List DyckStep × List DyckStep)
  | _, [] => none
  | d, U :: w => (tb (d + 1) w).map (fun p => (U :: p.1, p.2))
  | 0, D :: w => some ([], w)
  | d + 1, D :: w => (tb d w).map (fun p => (D :: p.1, p.2))

lemma tb_lr (t : BinaryTree Unit) : ∀ (d : ℕ) (s : List DyckStep),
    tb d (lrEnc t ++ s) = (tb d s).map (fun p => (lrEnc t ++ p.1, p.2)) := by
  induction t with
  | nil => intro d s; simp [lrEnc]
  | node _ l r ihl ihr =>
    intro d s
    simp only [lrEnc, List.cons_append, List.append_assoc, tb]
    rw [ihl, tb, ihr, Option.map_map, Option.map_map, Option.map_map]
    rfl

lemma tb_lr_D (t : BinaryTree Unit) (s : List DyckStep) :
    tb 0 (lrEnc t ++ D :: s) = some (lrEnc t, s) := by
  rw [tb_lr]; simp [tb]

lemma tb_lr_nil (t : BinaryTree Unit) (d : ℕ) : tb d (lrEnc t) = none := by
  have := tb_lr t d []
  simpa [tb] using this

lemma lr_inj : ∀ t t' : BinaryTree Unit, lrEnc t = lrEnc t' → t = t' := by
  intro t
  induction t with
  | nil => intro t' h; cases t' with
    | nil => rfl
    | node _ _ _ => simp [lrEnc] at h
  | node a l r ihl ihr =>
    intro t' h
    cases t' with
    | nil => simp [lrEnc] at h
    | node a' l' r' =>
      simp only [lrEnc, List.cons_append, List.cons.injEq, true_and] at h
      have := congrArg (tb 0) h
      rw [tb_lr_D, tb_lr_D] at this
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      rw [ihl l' this.1, ihr r' this.2]

lemma lr_length (t : BinaryTree Unit) : (lrEnc t).length = 2 * t.numNodes := by
  induction t with
  | nil => simp [lrEnc, BinaryTree.numNodes]
  | node _ l r ihl ihr =>
    simp only [lrEnc, List.length_cons, List.length_append, ihl, ihr, BinaryTree.numNodes]; ring

/-- Untagged spine parts. -/
def pre (σ : List Bool) (As Bs : List (BinaryTree Unit)) (i j : ℕ) : List DyckStep :=
  (spine σ As Bs i j).1.map Prod.fst

def post (σ : List Bool) (As Bs : List (BinaryTree Unit)) (i j : ℕ) : List DyckStep :=
  (spine σ As Bs i j).2.map Prod.fst

lemma untagged_fst (x : List DyckStep) : (untagged x).map Prod.fst = x := by
  simp [untagged, Function.comp_def]

lemma pre_nil (As Bs : List (BinaryTree Unit)) (i j : ℕ) : pre [] As Bs i j = [] := by
  simp [pre, spine]

lemma pre_true (σ : List Bool) (A : BinaryTree Unit) (As Bs : List (BinaryTree Unit)) (i j : ℕ) :
    pre (true :: σ) (A :: As) Bs i j = U :: lrEnc A ++ D :: pre σ As Bs (i + 1) j := by
  simp [pre, spine, untagged_fst]

lemma pre_false (σ : List Bool) (B : BinaryTree Unit) (As Bs : List (BinaryTree Unit)) (i j : ℕ) :
    pre (false :: σ) As (B :: Bs) i j = U :: pre σ As Bs i (j + 1) := by
  simp [pre, spine]

lemma post_nil (As Bs : List (BinaryTree Unit)) (i j : ℕ) : post [] As Bs i j = [] := by
  simp [post, spine]

lemma post_true (σ : List Bool) (A : BinaryTree Unit) (As Bs : List (BinaryTree Unit)) (i j : ℕ) :
    post (true :: σ) (A :: As) Bs i j = post σ As Bs (i + 1) j := by
  simp [post, spine]

lemma post_false (σ : List Bool) (B : BinaryTree Unit) (As Bs : List (BinaryTree Unit)) (i j : ℕ) :
    post (false :: σ) As (B :: Bs) i j = post σ As Bs i (j + 1) ++ D :: lrEnc B := by
  simp [post, spine, untagged_fst]

def Valid (σ : List Bool) (As Bs : List (BinaryTree Unit)) : Prop :=
  As.length = σ.count true ∧ Bs.length = σ.count false

lemma tb_pre : ∀ (σ : List Bool) (As Bs : List (BinaryTree Unit)) (i j d : ℕ), Valid σ As Bs →
    tb d (pre σ As Bs i j) = none := by
  intro σ
  induction σ with
  | nil => intro As Bs i j d _; simp [pre_nil, tb]
  | cons x σ ih =>
    intro As Bs i j d hv
    cases x with
    | true =>
      cases As with
      | nil => simp [Valid] at hv
      | cons A As =>
        rw [pre_true, List.cons_append, tb, tb_lr, tb]
        rw [ih As Bs (i + 1) j d ⟨by simpa [Valid] using hv.1, by simpa [Valid] using hv.2⟩]
        rfl
    | false =>
      cases Bs with
      | nil => simp [Valid] at hv
      | cons B Bs =>
        rw [pre_false, tb]
        rw [ih As Bs i (j + 1) (d + 1) ⟨by simpa [Valid] using hv.1, by simpa [Valid] using hv.2⟩]
        rfl

lemma pre_inj : ∀ (σ σ' : List Bool) (As Bs As' Bs' : List (BinaryTree Unit)) (i j i' j' : ℕ),
    Valid σ As Bs → Valid σ' As' Bs' → pre σ As Bs i j = pre σ' As' Bs' i' j' →
    σ = σ' ∧ As = As' := by
  intro σ
  induction σ with
  | nil =>
    intro σ' As Bs As' Bs' i j i' j' hv hv' h
    have hA : As = [] := by simpa using hv.1
    cases σ' with
    | nil =>
      have hA' : As' = [] := by simpa using hv'.1
      exact ⟨rfl, by rw [hA, hA']⟩
    | cons x σ' =>
      cases x with
      | true =>
        cases As' with
        | nil => simp [Valid] at hv'
        | cons _ _ => rw [pre_nil, pre_true] at h; simp at h
      | false =>
        cases Bs' with
        | nil => simp [Valid] at hv'
        | cons _ _ => rw [pre_nil, pre_false] at h; simp at h
  | cons x σ ih =>
    intro σ' As Bs As' Bs' i j i' j' hv hv' h
    have vt : ∀ {τ : List Bool} {A : BinaryTree Unit} {As Bs : List (BinaryTree Unit)},
        Valid (true :: τ) (A :: As) Bs → Valid τ As Bs := by
      intro τ A As Bs hv; exact ⟨by simpa using hv.1, by simpa using hv.2⟩
    have vf : ∀ {τ : List Bool} {B : BinaryTree Unit} {As Bs : List (BinaryTree Unit)},
        Valid (false :: τ) As (B :: Bs) → Valid τ As Bs := by
      intro τ B As Bs hv; exact ⟨by simpa using hv.1, by simpa using hv.2⟩
    cases σ' with
    | nil =>
      cases x with
      | true =>
        cases As with
        | nil => simp [Valid] at hv
        | cons _ _ => rw [pre_nil, pre_true] at h; simp at h
      | false =>
        cases Bs with
        | nil => simp [Valid] at hv
        | cons _ _ => rw [pre_nil, pre_false] at h; simp at h
    | cons x' σ' =>
      cases x with
      | true =>
        cases As with
        | nil => simp [Valid] at hv
        | cons A As =>
          cases x' with
          | true =>
            cases As' with
            | nil => simp [Valid] at hv'
            | cons A' As' =>
              rw [pre_true, pre_true] at h
              simp only [List.cons_append, List.cons.injEq, true_and] at h
              have := congrArg (tb 0) h
              rw [tb_lr_D, tb_lr_D] at this
              simp only [Option.some.injEq, Prod.mk.injEq] at this
              obtain ⟨h1, h2⟩ := ih σ' As Bs As' Bs' _ _ _ _ (vt hv) (vt hv') this.2
              exact ⟨by rw [h1], by rw [lr_inj _ _ this.1, h2]⟩
          | false =>
            cases Bs' with
            | nil => simp [Valid] at hv'
            | cons B' Bs' =>
              rw [pre_true, pre_false] at h
              simp only [List.cons_append, List.cons.injEq, true_and] at h
              have := congrArg (tb 0) h
              rw [tb_lr_D, tb_pre _ _ _ _ _ _ (vf hv')] at this
              simp at this
      | false =>
        cases Bs with
        | nil => simp [Valid] at hv
        | cons B Bs =>
          cases x' with
          | true =>
            cases As' with
            | nil => simp [Valid] at hv'
            | cons A' As' =>
              rw [pre_false, pre_true] at h
              simp only [List.cons_append, List.cons.injEq, true_and] at h
              have := congrArg (tb 0) h
              rw [tb_lr_D, tb_pre _ _ _ _ _ _ (vf hv)] at this
              simp at this
          | false =>
            cases Bs' with
            | nil => simp [Valid] at hv'
            | cons B' Bs' =>
              rw [pre_false, pre_false] at h
              simp only [List.cons.injEq, true_and] at h
              obtain ⟨h1, h2⟩ := ih σ' As Bs As' Bs' _ _ _ _ (vf hv) (vf hv') h
              exact ⟨by rw [h1], h2⟩

/-- `D (B_k) D (B_{k-1}) …` read left to right. -/
def Qp : List (BinaryTree Unit) → List DyckStep
  | [] => []
  | B :: Bs => D :: lrEnc B ++ Qp Bs

lemma Qp_snoc (l : List (BinaryTree Unit)) (B : BinaryTree Unit) :
    Qp (l ++ [B]) = Qp l ++ D :: lrEnc B := by
  induction l with
  | nil => simp [Qp]
  | cons C l ih => simp [Qp, ih]

lemma post_eq : ∀ (σ : List Bool) (As Bs : List (BinaryTree Unit)) (i j : ℕ), Valid σ As Bs →
    post σ As Bs i j = Qp Bs.reverse := by
  intro σ
  induction σ with
  | nil =>
    intro As Bs i j hv
    have hB : Bs = [] := by simpa using hv.2
    simp [post_nil, hB, Qp]
  | cons x σ ih =>
    intro As Bs i j hv
    cases x with
    | true =>
      cases As with
      | nil => simp [Valid] at hv
      | cons A As =>
        rw [post_true, ih _ _ _ _ ⟨by simpa using hv.1, by simpa using hv.2⟩]
    | false =>
      cases Bs with
      | nil => simp [Valid] at hv
      | cons B Bs =>
        rw [post_false, ih _ _ _ _ ⟨by simpa using hv.1, by simpa using hv.2⟩, List.reverse_cons,
          Qp_snoc]

lemma Qp_inj : ∀ l l' : List (BinaryTree Unit), Qp l = Qp l' → l = l' := by
  intro l
  induction l with
  | nil => intro l' h; cases l' with
    | nil => rfl
    | cons _ _ => simp [Qp] at h
  | cons B l ih =>
    intro l' h
    cases l' with
    | nil => simp [Qp] at h
    | cons B' l' =>
      simp only [Qp, List.cons_append, List.cons.injEq, true_and] at h
      cases l with
      | nil =>
        cases l' with
        | nil =>
          simp only [Qp, List.append_nil] at h
          rw [lr_inj _ _ h]
        | cons B'' l'' =>
          simp only [Qp, List.append_nil] at h
          have := congrArg (tb 0) h
          rw [tb_lr_nil, List.cons_append, tb_lr_D] at this
          simp at this
      | cons C m =>
        cases l' with
        | nil =>
          simp only [Qp, List.append_nil] at h
          have := congrArg (tb 0) h
          rw [tb_lr_nil, List.cons_append, tb_lr_D] at this
          simp at this
        | cons C' m' =>
          have h2 : lrEnc B ++ D :: (lrEnc C ++ Qp m) = lrEnc B' ++ D :: (lrEnc C' ++ Qp m') := by
            simpa [Qp] using h
          have := congrArg (tb 0) h2
          rw [tb_lr_D, tb_lr_D] at this
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          have e1 := lr_inj _ _ this.1
          have e2 : Qp (C :: m) = Qp (C' :: m') := by simp only [Qp, List.cons_append]; rw [this.2]
          rw [e1, ih _ e2]

lemma pre_length : ∀ (σ : List Bool) (As Bs : List (BinaryTree Unit)) (i j : ℕ), Valid σ As Bs →
    (pre σ As Bs i j).length =
      2 * (As.map BinaryTree.numNodes).sum + 2 * σ.count true + σ.count false := by
  intro σ
  induction σ with
  | nil =>
    intro As Bs i j hv
    have hA : As = [] := by simpa using hv.1
    simp [pre_nil, hA]
  | cons x σ ih =>
    intro As Bs i j hv
    cases x with
    | true =>
      cases As with
      | nil => simp [Valid] at hv
      | cons A As =>
        rw [pre_true]
        simp only [List.length_cons, List.length_append, lr_length]
        rw [ih _ _ _ _ ⟨by simpa using hv.1, by simpa using hv.2⟩]
        simp only [List.map_cons, List.sum_cons, List.count_cons]
        simp; ring
    | false =>
      cases Bs with
      | nil => simp [Valid] at hv
      | cons B Bs =>
        rw [pre_false, List.length_cons, ih _ _ _ _ ⟨by simpa using hv.1, by simpa using hv.2⟩]
        simp only [List.count_cons]
        simp; ring

lemma count_ofFn {m : ℕ} (f : Fin m → Bool) (b : Bool) :
    (List.ofFn f).count b = (Finset.univ.filter fun k => f k = b).card := by
  rw [Finset.card_filter]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Fin.sum_univ_succ]
    by_cases h : f 0 = b <;> simp [h] <;> ring

lemma valid_of (u : ℕ) (A B : Fin u → BinaryTree Unit) (σ : Fin (2 * u) → Bool)
    (hσ : σ ∈ sigmaWords u) : Valid (List.ofFn σ) (List.ofFn A) (List.ofFn B) := by
  simp only [sigmaWords, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  have ht : (List.ofFn σ).count true = u := by rw [count_ofFn, hσ]
  have hf : (List.ofFn σ).count false = u := by
    rw [count_ofFn]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * u))))
      (fun k => σ k = true)
    simp only [Finset.card_univ, Fintype.card_fin, hσ, Bool.not_eq_true] at this
    omega
  exact ⟨by rw [List.length_ofFn, ht], by rw [List.length_ofFn, hf]⟩

theorem main (u a b : ℕ) (hu : 1 ≤ u) :
    (∀ A B : Fin u → BinaryTree Unit, ∀ σ : Fin (2 * u) → Bool,
        forestSize A = a → forestSize B = b → σ ∈ sigmaWords u →
          (blockPre u A B σ).length = 2 * a + 3 * u) ∧
      (∀ A B A' B' : Fin u → BinaryTree Unit, ∀ σ σ' : Fin (2 * u) → Bool,
        forestSize A = a → forestSize B = b → σ ∈ sigmaWords u →
        forestSize A' = a → forestSize B' = b → σ' ∈ sigmaWords u →
          blockWord u A B σ = blockWord u A' B' σ' → A = A' ∧ B = B' ∧ σ = σ') := by
  have hlen : ∀ A B : Fin u → BinaryTree Unit, ∀ σ : Fin (2 * u) → Bool,
      forestSize A = a → σ ∈ sigmaWords u →
        (pre (List.ofFn σ) (List.ofFn A) (List.ofFn B) 0 0).length = 2 * a + 3 * u := by
    intro A B σ hA hσ
    have hv := valid_of u A B σ hσ
    rw [pre_length _ _ _ _ _ hv]
    have h1 : (List.ofFn σ).count true = u := by have := hv.1; rw [List.length_ofFn] at this; exact this.symm
    have h2 : (List.ofFn σ).count false = u := by have := hv.2; rw [List.length_ofFn] at this; exact this.symm
    have h3 : ((List.ofFn A).map BinaryTree.numNodes).sum = a := by
      rw [List.map_ofFn, List.sum_ofFn]; exact hA
    rw [h1, h2, h3]; ring
  refine ⟨fun A B σ hA hB hσ => ?_, fun A B A' B' σ σ' hA hB hσ hA' hB' hσ' h => ?_⟩
  · have := hlen A B σ hA hσ
    unfold pre at this
    rw [List.length_map] at this
    exact this
  · have hw : ∀ A B σ, blockWord u A B σ =
        pre (List.ofFn σ) (List.ofFn A) (List.ofFn B) 0 0 ++
          post (List.ofFn σ) (List.ofFn A) (List.ofFn B) 0 0 := by
      intro A B σ; simp [blockWord, blockTagged, pre, post]
    rw [hw, hw] at h
    have hv := valid_of u A B σ hσ
    have hv' := valid_of u A' B' σ' hσ'
    obtain ⟨hpre, hpost⟩ := List.append_inj h (by rw [hlen A B σ hA hσ, hlen A' B' σ' hA' hσ'])
    obtain ⟨e1, e2⟩ := pre_inj _ _ _ _ _ _ _ _ _ _ hv hv' hpre
    rw [post_eq _ _ _ _ _ hv, post_eq _ _ _ _ _ hv'] at hpost
    have e3 := List.reverse_injective (Qp_inj _ _ hpost)
    exact ⟨List.ofFn_injective e2, List.ofFn_injective e3, List.ofFn_injective e1⟩

end CPT41

open CellProbeTree.Matching in
theorem solution (u a b : ℕ) (hu : 1 ≤ u) :
    (∀ A B : Fin u → BinaryTree Unit, ∀ σ : Fin (2 * u) → Bool,
        forestSize A = a → forestSize B = b → σ ∈ sigmaWords u →
          (blockPre u A B σ).length = 2 * a + 3 * u) ∧
      (∀ A B A' B' : Fin u → BinaryTree Unit, ∀ σ σ' : Fin (2 * u) → Bool,
        forestSize A = a → forestSize B = b → σ ∈ sigmaWords u →
        forestSize A' = a → forestSize B' = b → σ' ∈ sigmaWords u →
          blockWord u A B σ = blockWord u A' B' σ' → A = A' ∧ B = B' ∧ σ = σ') :=
  CPT41.main u a b hu

