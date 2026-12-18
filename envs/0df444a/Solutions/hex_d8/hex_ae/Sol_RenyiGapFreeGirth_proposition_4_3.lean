-- Prove2me | solution 1 for RenyiGapFreeGirth.proposition_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:52:49.575717+00:00
-- url     : https://prove2.me/submissions/0eef2c12-f861-4ea6-84b4-faf079bac739

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel

open Matrix
open scoped ComplexOrder

set_option autoImplicit false

open RenyiGapFreeGirth

namespace P43

/-! ### Free-group facts about letters -/

section FG
variable {k : ℕ}

lemma letterElt_eq_mk (j : Fin k) (b : Bool) : letterElt j b = FreeGroup.mk [(j, !b)] := by
  unfold letterElt
  cases b
  · simp [FreeGroup.of]
  · simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

lemma toWord_letterElt (j : Fin k) (b : Bool) : (letterElt j b).toWord = [(j, !b)] := by
  rw [letterElt_eq_mk, FreeGroup.toWord_mk]; rfl

lemma letterElt_ne_one (j : Fin k) (b : Bool) : letterElt j b ≠ 1 := by
  intro h
  have := congrArg FreeGroup.toWord h
  rw [toWord_letterElt, FreeGroup.toWord_one] at this
  exact List.cons_ne_nil _ _ this

lemma letterElt_inj {j j' : Fin k} {b b' : Bool} (h : letterElt j b = letterElt j' b') :
    j = j' ∧ b = b' := by
  have := congrArg FreeGroup.toWord h
  rw [toWord_letterElt, toWord_letterElt] at this
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at this
  refine ⟨this.1, ?_⟩
  have h2 := this.2
  cases b <;> cases b' <;> simp_all

lemma letterElt_inv (j : Fin k) (b : Bool) : (letterElt j b)⁻¹ = letterElt j (!b) := by
  unfold letterElt; cases b <;> simp

lemma letter_mul_inv_toWord {j j' : Fin k} {b b' : Bool} (hne : ¬ (j = j' ∧ b = b')) :
    (letterElt j b * (letterElt j' b')⁻¹).toWord = [(j, !b), (j', b')] := by
  rw [letterElt_inv, letterElt_eq_mk, letterElt_eq_mk, FreeGroup.mul_mk, FreeGroup.toWord_mk]
  simp only [List.cons_append, List.nil_append, Bool.not_not]
  rw [FreeGroup.reduce.cons, FreeGroup.reduce_singleton]
  simp only
  rw [if_neg]
  intro h
  apply hne
  refine ⟨h.1, ?_⟩
  have := h.2
  cases b <;> cases b' <;> simp_all

lemma letter_mul_inv_inj {j1 j1' j2 j2' : Fin k} {b1 b1' b2 b2' : Bool}
    (h1 : ¬ (j1 = j1' ∧ b1 = b1')) (h2 : ¬ (j2 = j2' ∧ b2 = b2'))
    (h : letterElt j1 b1 * (letterElt j1' b1')⁻¹ = letterElt j2 b2 * (letterElt j2' b2')⁻¹) :
    (j1 = j2 ∧ b1 = b2) ∧ (j1' = j2' ∧ b1' = b2') := by
  have := congrArg FreeGroup.toWord h
  rw [letter_mul_inv_toWord h1, letter_mul_inv_toWord h2] at this
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at this
  obtain ⟨⟨hj, hb⟩, ⟨hj', hb'⟩⟩ := this
  refine ⟨⟨hj, ?_⟩, ⟨hj', hb'⟩⟩
  cases b1 <;> cases b2 <;> simp_all

end FG

/-! ### The relative products `g_a g_{a'}^{-1}` for `r = 1` -/

section Rel
variable {k γ : ℕ}

/-- The colour of a branch label. -/
def al (s : Br k γ 1) : Fin γ := (s 0).1
/-- The letter of a branch label. -/
def Lt (s : Br k γ 1) : FreeGroup (Fin k) := letterElt (s 0).2.1 (s 0).2.2
/-- The relative product. -/
def rel (x : Br k γ 1 × Br k γ 1) : G k γ 1 := gs x.1 * (gs x.2)⁻¹
/-- The inverse letter. -/
def invB (s : Br k γ 1) : Br k γ 1 := fun _ => ((s 0).1, (s 0).2.1, !(s 0).2.2)

lemma br_ext {s t : Br k γ 1} (h : s 0 = t 0) : s = t := by
  funext i; rw [Subsingleton.elim i 0]; exact h

lemma br_eq_of {s t : Br k γ 1} (ha : al s = al t) (hl : Lt s = Lt t) : s = t := by
  apply br_ext
  obtain ⟨h1, h2⟩ := letterElt_inj hl
  exact Prod.ext ha (Prod.ext h1 h2)

lemma Lt_ne_one (s : Br k γ 1) : Lt s ≠ 1 := letterElt_ne_one _ _

lemma al_invB (s : Br k γ 1) : al (invB s) = al s := rfl
lemma Lt_invB (s : Br k γ 1) : Lt (invB s) = (Lt s)⁻¹ := by
  unfold Lt invB; rw [letterElt_inv]

lemma gs_apply (s : Br k γ 1) (l : Leg γ 1) : gs s l = if l.1 = al s then Lt s else 1 := by
  unfold gs al Lt
  rw [Subsingleton.elim l.2 0]

lemma rel_apply (x : Br k γ 1 × Br k γ 1) (a : Fin γ) :
    rel x (a, 0) = (if a = al x.1 then Lt x.1 else 1) * (if a = al x.2 then Lt x.2 else 1)⁻¹ := by
  unfold rel
  rw [Pi.mul_apply, Pi.inv_apply, gs_apply, gs_apply]

lemma rel_ext {x y : Br k γ 1 × Br k γ 1} (h : ∀ a : Fin γ, rel x (a, 0) = rel y (a, 0)) :
    rel x = rel y := by
  funext l
  have := h l.1
  rw [show l = (l.1, 0) from Prod.ext rfl (Subsingleton.elim _ _)]
  exact this

lemma Lt_mul_inv_ne_one {s t : Br k γ 1} (ha : al s = al t) (hne : s ≠ t) :
    Lt s * (Lt t)⁻¹ ≠ 1 := by
  intro h
  apply hne
  exact br_eq_of ha (mul_inv_eq_one.mp h)

/-- Type D: `rel (t, t') = 1 ↔ t = t'`. -/
lemma rel_eq_one_iff (t t' : Br k γ 1) : rel (t, t') = 1 ↔ t = t' := by
  constructor
  · intro h
    by_contra hne
    have h1 := congrFun h (al t, 0)
    rw [rel_apply] at h1
    simp only [if_true, Pi.one_apply] at h1
    by_cases ha : al t = al t'
    · rw [if_pos ha] at h1
      exact Lt_mul_inv_ne_one ha hne h1
    · rw [if_neg ha, inv_one, mul_one] at h1
      exact Lt_ne_one t h1
  · rintro rfl
    unfold rel; exact mul_inv_cancel _

/-- Type O: different colours. -/
lemma rel_eq_iff_O {s s' : Br k γ 1} (hss : al s ≠ al s') (t t' : Br k γ 1) :
    rel (t, t') = rel (s, s') ↔ (t = s ∧ t' = s') ∨ (t = invB s' ∧ t' = invB s) := by
  constructor
  · intro h
    have hA := congrFun h (al s, 0)
    have hA' := congrFun h (al s', 0)
    rw [rel_apply, rel_apply] at hA hA'
    simp only [if_true, if_neg hss, if_neg (Ne.symm hss), inv_one, mul_one, one_mul] at hA hA'
    by_cases htt : al t = al t'
    · exfalso
      by_cases h1 : al s = al t
      · have h2 : al s' ≠ al t := fun h2 => hss (h1.trans h2.symm)
        rw [if_neg h2, if_neg (htt ▸ h2), inv_one, mul_one] at hA'
        exact Lt_ne_one s' (inv_eq_one.mp hA'.symm)
      · rw [if_neg h1, if_neg (htt ▸ h1), inv_one, mul_one] at hA
        exact Lt_ne_one s hA.symm
    · by_cases h1 : al s = al t
      · have h1' : al s ≠ al t' := fun h => htt (h1.symm.trans h)
        rw [if_pos h1, if_neg h1', inv_one, mul_one] at hA
        have h2 : al s' ≠ al t := fun h2 => hss (h1.trans h2.symm)
        rw [if_neg h2, one_mul] at hA'
        by_cases h3 : al s' = al t'
        · rw [if_pos h3] at hA'
          left
          exact ⟨br_eq_of h1.symm hA, br_eq_of h3.symm (inv_injective hA')⟩
        · rw [if_neg h3, inv_one] at hA'
          exact absurd (inv_eq_one.mp hA'.symm) (Lt_ne_one s')
      · by_cases h1' : al s = al t'
        · rw [if_neg h1, if_pos h1', one_mul] at hA
          right
          by_cases h2 : al s' = al t
          · rw [if_pos h2] at hA'
            have h2' : al s' ≠ al t' := fun h => hss (h1'.trans h.symm)
            rw [if_neg h2', inv_one, mul_one] at hA'
            refine ⟨br_eq_of (by rw [al_invB]; exact h2.symm) (by rw [Lt_invB]; exact hA'), ?_⟩
            refine br_eq_of (by rw [al_invB]; exact h1'.symm) ?_
            rw [Lt_invB, ← hA, inv_inv]
          · rw [if_neg h2, one_mul] at hA'
            have h2' : al s' ≠ al t' := fun h => hss (h1'.trans h.symm)
            rw [if_neg h2', inv_one] at hA'
            exact absurd (inv_eq_one.mp hA'.symm) (Lt_ne_one s')
        · rw [if_neg h1, if_neg h1', inv_one, mul_one] at hA
          exact absurd hA.symm (Lt_ne_one s)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply rel_ext
      intro a
      rw [rel_apply, rel_apply]
      simp only [al_invB, Lt_invB]
      by_cases h1 : a = al s
      · subst h1
        simp [hss]
      · by_cases h2 : a = al s'
        · subst h2; simp [h1]
        · simp [h1, h2]

/-- Type P: same colour, different letters. -/
lemma rel_eq_iff_P {s s' : Br k γ 1} (hss : al s = al s') (hne : s ≠ s') (t t' : Br k γ 1) :
    rel (t, t') = rel (s, s') ↔ t = s ∧ t' = s' := by
  constructor
  · intro h
    have hval : ∀ a : Fin γ, rel (s, s') (a, 0) = if a = al s then Lt s * (Lt s')⁻¹ else 1 := by
      intro a; rw [rel_apply]; simp only [← hss]; split_ifs <;> simp
    have hne1 := Lt_mul_inv_ne_one hss hne
    by_cases htt : t = t'
    · subst htt
      have := (rel_eq_one_iff t t).mpr rfl
      rw [this] at h
      have h2 := congrFun h (al s, 0)
      rw [hval, if_pos rfl] at h2
      exact absurd h2.symm hne1
    · by_cases ha : al t = al t'
      · have h2 := congrFun h (al t, 0)
        rw [hval, rel_apply] at h2
        simp only [if_true, ← ha] at h2
        have hne2 := Lt_mul_inv_ne_one ha htt
        by_cases h3 : al t = al s
        · rw [if_pos h3] at h2
          have := letter_mul_inv_inj (j1 := (t 0).2.1) (b1 := (t 0).2.2) (j1' := (t' 0).2.1)
            (b1' := (t' 0).2.2) (j2 := (s 0).2.1) (b2 := (s 0).2.2) (j2' := (s' 0).2.1)
            (b2' := (s' 0).2.2) ?_ ?_ h2
          · obtain ⟨⟨h4, h5⟩, ⟨h6, h7⟩⟩ := this
            refine ⟨br_ext (Prod.ext h3 (Prod.ext h4 h5)), br_ext (Prod.ext ?_ (Prod.ext h6 h7))⟩
            show al t' = al s'
            rw [← ha, h3, hss]
          · intro hh; apply htt; exact br_eq_of ha (by unfold Lt; rw [hh.1, hh.2])
          · intro hh; apply hne; exact br_eq_of hss (by unfold Lt; rw [hh.1, hh.2])
        · rw [if_neg h3] at h2
          exact absurd h2 hne2
      · exfalso
        have h2 := congrFun h (al t, 0)
        rw [hval, rel_apply] at h2
        simp only [if_true, if_neg ha, inv_one, mul_one] at h2
        have h3 := congrFun h (al t', 0)
        rw [hval, rel_apply] at h3
        simp only [if_true, if_neg (Ne.symm ha), one_mul] at h3
        by_cases h4 : al t = al s
        · by_cases h5 : al t' = al s
          · exact ha (h4.trans h5.symm)
          · rw [if_neg h5] at h3
            exact Lt_ne_one t' (inv_eq_one.mp h3)
        · rw [if_neg h4] at h2
          exact Lt_ne_one t h2
  · rintro ⟨rfl, rfl⟩; rfl

end Rel

/-! ### Entries of `Z_F` -/

section Z
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma trace_mul_single_mul (A B : Matrix ι ι ℂ) (i j : ι) :
    (A * Matrix.single i j (1 : ℂ) * B).trace = (B * A) j i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_single]
  simp

lemma toC_apply (M : Matrix ι ι ℝ) (i j : ι) : toC M i j = ((M i j : ℝ) : ℂ) := rfl

lemma toC_mul' (A B : Matrix ι ι ℝ) : toC (A * B) = toC A * toC B :=
  Matrix.map_mul (f := Complex.ofRealHom)

lemma toC_one' : toC (1 : Matrix ι ι ℝ) = 1 :=
  Matrix.map_one _ (by simp) (by simp)

lemma toC_sub' (A B : Matrix ι ι ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

lemma toC_conjTranspose' (A : Matrix ι ι ℝ) : (toC A)ᴴ = toC Aᵀ := by
  ext i j; simp [toC, conjTranspose_apply, transpose_apply]

/-- `Φ_F(E_ij)` entrywise. -/
lemma chan_single (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (i j : ι) (s t : κ) :
    chanForm W F (Matrix.single i j (1 : ℂ)) s t =
      ((((Fintype.card κ : ℝ))⁻¹ * ((F * (W t)ᵀ * W s * F : Matrix ι ι ℝ) j i) +
        if s = t then ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i) else 0 : ℝ) : ℂ) := by
  unfold chanForm
  rw [show toC (W s) * toC F * Matrix.single i j (1 : ℂ) * toC F *
      (toC (W t))ᴴ = (toC (W s) * toC F) * Matrix.single i j (1 : ℂ) * (toC F * (toC (W t))ᴴ) by
    simp only [Matrix.mul_assoc]]
  rw [trace_mul_single_mul, show (1 - toC F * toC F) * Matrix.single i j (1 : ℂ) =
      (1 - toC F * toC F) * Matrix.single i j (1 : ℂ) * 1 by rw [Matrix.mul_one]]
  rw [trace_mul_single_mul, Matrix.one_mul]
  have e1 : toC F * (toC (W t))ᴴ * (toC (W s) * toC F) = toC (F * (W t)ᵀ * W s * F) := by
    rw [toC_conjTranspose', toC_mul', toC_mul', toC_mul']; simp only [Matrix.mul_assoc]
  have e2 : (1 - toC F * toC F) = toC (1 - F * F) := by rw [toC_sub', toC_one', toC_mul']
  rw [e1, e2, toC_apply, toC_apply]
  split_ifs <;> push_cast <;> ring

/-- `Z_F` entrywise, as a double sum. -/
lemma Zout_apply (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (a a' b b' : κ) :
    Zout W F (a, a') (b, b') = ((((Fintype.card ι : ℝ))⁻¹ * ∑ i, ∑ j,
      ((((Fintype.card κ : ℝ))⁻¹ * ((F * (W b)ᵀ * W a * F : Matrix ι ι ℝ) j i) +
        if a = b then ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i) else 0) *
      (((Fintype.card κ : ℝ))⁻¹ * ((F * (W b')ᵀ * W a' * F : Matrix ι ι ℝ) j i) +
        if a' = b' then ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i) else 0)) :
      ℝ) : ℂ) := by
  unfold Zout tensorSq bell
  simp only [Fintype.sum_prod_type, chan_single]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_eq_single j]
    · simp only [and_self, if_true]
      ring
    · intro j' _ hj'
      simp [Ne.symm hj']
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun j' _ => ?_))
    simp [Ne.symm hi']
  · intro h; exact absurd (Finset.mem_univ i) h

lemma dsum (M N : Matrix ι ι ℝ) : ∑ i, ∑ j, M j i * N j i = (M * Nᵀ).trace := by
  simp only [trace, diag, mul_apply, transpose_apply]
  rw [Finset.sum_comm]

lemma dsum4 (p q r s : ℝ) (M N M' N' : Matrix ι ι ℝ) :
    ∑ i, ∑ j, (p * M j i + q * N j i) * (r * M' j i + s * N' j i) =
      p * r * (M * M'ᵀ).trace + p * s * (M * N'ᵀ).trace + q * r * (N * M'ᵀ).trace +
        q * s * (N * N'ᵀ).trace := by
  rw [← dsum, ← dsum, ← dsum, ← dsum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

end Z

/-! ### `Z_0` for `r = 1` via the four-letter condition -/

section Z0
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k γ : ℕ}

lemma norm_gs_le (s : Br k γ 1) (l : Leg γ 1) : (gs s l).norm ≤ 1 := by
  rw [gs_apply]
  split_ifs
  · unfold Lt letterElt
    split_ifs
    · rw [FreeGroup.norm_inv_eq, FreeGroup.norm_of]
    · rw [FreeGroup.norm_of]
  · simp [FreeGroup.norm_eq_zero.mpr rfl]

lemma brOf_transpose (π : G k γ 1 →* Matrix.orthogonalGroup ι ℝ) (g : G k γ 1) :
    ((π g : Matrix ι ι ℝ))ᵀ = (π g⁻¹ : Matrix ι ι ℝ) := by
  rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]

lemma Z0_apply (π : G k γ 1 →* Matrix.orthogonalGroup ι ℝ)
    (h62 : FourLetter (fun x => (π x : Matrix ι ι ℝ))) (a a' b b' : Br k γ 1) :
    Zout (brOf π) 1 (a, a') (b, b') =
      ((((Fintype.card (Br k γ 1) : ℝ))⁻¹ ^ 2 *
        (if rel (a, a') = rel (b, b') then 1 else 0) : ℝ) : ℂ) := by
  rw [Zout_apply]
  congr 1
  simp only [Matrix.mul_one, Matrix.one_mul, sub_self, Matrix.zero_apply, mul_zero, ite_self,
    add_zero]
  set D := Fintype.card (Br k γ 1)
  have e1 : ∑ i, ∑ j, ((D : ℝ)⁻¹ * ((brOf π b)ᵀ * brOf π a) j i) *
      ((D : ℝ)⁻¹ * ((brOf π b')ᵀ * brOf π a') j i) =
      (D : ℝ)⁻¹ ^ 2 * ((brOf π b)ᵀ * brOf π a * ((brOf π b')ᵀ * brOf π a')ᵀ).trace := by
    rw [← dsum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [e1]
  have e2 : (brOf π b)ᵀ * brOf π a * ((brOf π b')ᵀ * brOf π a')ᵀ =
      (π ((gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b') : Matrix ι ι ℝ) := by
    simp only [brOf, transpose_mul, transpose_transpose, brOf_transpose, map_mul,
      Submonoid.coe_mul, Matrix.mul_assoc, inv_inv]
  rw [e2]
  have hnorm : ∀ l, (((gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b') l).norm ≤ 4 := by
    intro l
    simp only [Pi.mul_apply, Pi.inv_apply]
    have h1 := norm_gs_le b l
    have h2 := norm_gs_le a l
    have h3 := norm_gs_le a' l
    have h4 := norm_gs_le b' l
    calc _ ≤ ((gs b l)⁻¹ * gs a l * (gs a' l)⁻¹).norm + (gs b' l).norm := FreeGroup.norm_mul_le _ _
      _ ≤ ((gs b l)⁻¹ * gs a l).norm + ((gs a' l)⁻¹).norm + (gs b' l).norm := by
          gcongr; exact FreeGroup.norm_mul_le _ _
      _ ≤ ((gs b l)⁻¹).norm + (gs a l).norm + ((gs a' l)⁻¹).norm + (gs b' l).norm := by
          gcongr; exact FreeGroup.norm_mul_le _ _
      _ ≤ 4 := by rw [FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq]; omega
  have h := h62 _ hnorm
  simp only at h
  have hiff : (gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b' = 1 ↔ rel (a, a') = rel (b, b') := by
    unfold rel
    constructor
    · intro hx
      calc gs a * (gs a')⁻¹ = gs b * ((gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b') * (gs b')⁻¹ := by group
        _ = gs b * (gs b')⁻¹ := by rw [hx]; group
    · intro hx
      calc (gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b' = (gs b)⁻¹ * (gs a * (gs a')⁻¹) * gs b' := by group
        _ = 1 := by rw [hx]; group
  unfold ntr at h
  rw [show (Fintype.card ι : ℝ)⁻¹ * ((D : ℝ)⁻¹ ^ 2 *
      ((π ((gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b') : Matrix ι ι ℝ)).trace) =
      (D : ℝ)⁻¹ ^ 2 * ((Fintype.card ι : ℝ)⁻¹ *
      ((π ((gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b') : Matrix ι ι ℝ)).trace) by ring, h]
  by_cases hx : (gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b' = 1
  · rw [if_pos hx, if_pos (hiff.mp hx)]
  · rw [if_neg hx, if_neg (fun h' => hx (hiff.mpr h'))]

end Z0

/-! ### Fibres of the relative product -/

section Count
variable {k γ : ℕ}

/-- The fibre of `rel` through `x`. -/
def fib (x : Br k γ 1 × Br k γ 1) : Finset (Br k γ 1 × Br k γ 1) :=
  Finset.univ.filter (fun y => rel y = rel x)

lemma card_diag : (Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => y.1 = y.2)).card =
    Fintype.card (Br k γ 1) := by
  rw [show Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => y.1 = y.2) =
      Finset.univ.map ⟨fun t => (t, t), fun a b h => (Prod.mk.inj h).1⟩ from ?_]
  · simp
  · ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h; exact ⟨y.1, Prod.ext rfl h⟩
    · rintro ⟨t, rfl⟩; rfl

lemma fib_card_D (x : Br k γ 1 × Br k γ 1) (h : x.1 = x.2) :
    (fib x).card = Fintype.card (Br k γ 1) := by
  have hx : rel x = 1 := (rel_eq_one_iff x.1 x.2).mpr h
  have : fib x = Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => y.1 = y.2) := by
    ext y
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, hx]
    exact rel_eq_one_iff y.1 y.2
  rw [this, card_diag]

lemma fib_card_O (x : Br k γ 1 × Br k γ 1) (h : al x.1 ≠ al x.2) : (fib x).card = 2 := by
  have : fib x = {x, (invB x.2, invB x.1)} := by
    ext y
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have := rel_eq_iff_O h y.1 y.2
    constructor
    · intro hy
      rcases this.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact Prod.ext h1 h2
      · right; exact Prod.ext h1 h2
    · rintro (rfl | rfl)
      · rfl
      · exact this.mpr (Or.inr ⟨rfl, rfl⟩)
  rw [this, Finset.card_insert_of_notMem, Finset.card_singleton]
  intro hx
  rw [Finset.mem_singleton] at hx
  apply h
  have := congrArg (fun y => al y.1) hx
  simp only [al_invB] at this
  exact this

lemma fib_card_P (x : Br k γ 1 × Br k γ 1) (h : al x.1 = al x.2) (hne : x.1 ≠ x.2) :
    (fib x).card = 1 := by
  have : fib x = {x} := by
    ext y
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have := rel_eq_iff_P h hne y.1 y.2
    constructor
    · intro hy; obtain ⟨h1, h2⟩ := this.mp hy; exact Prod.ext h1 h2
    · rintro rfl; rfl
  rw [this, Finset.card_singleton]

lemma card_Br : Fintype.card (Br k γ 1) = 2 * γ * k := by
  simp only [Fintype.card_fun, Fintype.card_fin, pow_one, Fintype.card_prod, Fintype.card_bool]
  ring

lemma card_al (a : Fin γ) : (Finset.univ.filter (fun t : Br k γ 1 => al t = a)).card = 2 * k := by
  rw [Finset.card_filter]
  have e := Equiv.sum_comp (Equiv.funUnique (Fin 1) (Letter k γ)).symm
    (fun t : Br k γ 1 => if al t = a then 1 else 0)
  rw [← e]
  have hal : ∀ u : Letter k γ, al ((Equiv.funUnique (Fin 1) (Letter k γ)).symm u) = u.1 :=
    fun u => rfl
  simp only [hal]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [Fintype.card_prod]; ring
  · intro b _ hb; simp [hb]
  · simp

lemma card_sameal : (Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => al y.1 = al y.2)).card =
    Fintype.card (Br k γ 1) * (2 * k) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have : ∀ s : Br k γ 1, ∑ t : Br k γ 1, (if al s = al t then 1 else 0) = 2 * k := by
    intro s
    rw [← Finset.card_filter, ← card_al (al s)]
    congr 1; ext t; simp [eq_comm]
  simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul]

lemma card_O : (Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => al y.1 ≠ al y.2)).card =
    Fintype.card (Br k γ 1) * Fintype.card (Br k γ 1) - Fintype.card (Br k γ 1) * (2 * k) := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Br k γ 1 × Br k γ 1)))
    (fun y => al y.1 = al y.2)
  rw [card_sameal, Finset.card_univ, Fintype.card_prod] at h
  show (Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => ¬ al y.1 = al y.2)).card = _
  omega

lemma card_P : (Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 =>
    al y.1 = al y.2 ∧ y.1 ≠ y.2)).card =
    Fintype.card (Br k γ 1) * (2 * k) - Fintype.card (Br k γ 1) := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => al y.1 = al y.2))
    (fun y => y.1 ≠ y.2)
  rw [card_sameal, Finset.filter_filter, Finset.filter_filter] at h
  have e : Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => al y.1 = al y.2 ∧ ¬ y.1 ≠ y.2) =
      Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => y.1 = y.2) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h], h⟩
  rw [e, card_diag] at h
  omega

end Count

/-! ### Spectral bookkeeping -/

section Spec
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma eig_multiset_of_charpoly {A : Matrix X X ℂ} (hA : A.IsHermitian) (d : X → ℝ)
    (h : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ))) :
    Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
  have h1 := hA.charpoly_eq
  have e1 := Polynomial.roots_multiset_prod_X_sub_C
    (Multiset.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) Finset.univ.val)
  have e2 := Polynomial.roots_multiset_prod_X_sub_C
    (Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val)
  have h3 : Multiset.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) Finset.univ.val =
      Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [← e1, ← e2]
    congr 1
    simp only [Multiset.map_map, Function.comp_def]
    have k1 : (Multiset.map (fun i => Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ))
        Finset.univ.val).prod = A.charpoly := by rw [h1]; rfl
    have k2 : (Multiset.map (fun i => Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ))
        Finset.univ.val).prod = A.charpoly := by rw [h]; rfl
    rw [k1, k2]
  have h4 := congrArg (Multiset.map Complex.re) h3
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at h4
  exact h4

lemma eig_multiset_reindex {A : Matrix X X ℂ} (hA : A.IsHermitian) (e : X ≃ Y)
    (hB : (Matrix.reindex e e A).IsHermitian) :
    Multiset.map hB.eigenvalues Finset.univ.val = Multiset.map hA.eigenvalues Finset.univ.val := by
  have h := hA.charpoly_eq
  have h2 : (Matrix.reindex e e A).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((hA.eigenvalues (e.symm i) : ℝ) : ℂ)) := by
    rw [Matrix.charpoly_reindex, h]
    exact (Equiv.prod_comp e.symm (fun i => Polynomial.X - Polynomial.C
      ((hA.eigenvalues i : ℝ) : ℂ))).symm
  rw [eig_multiset_of_charpoly hB _ h2]
  rw [show (fun i => hA.eigenvalues (e.symm i)) = hA.eigenvalues ∘ e.symm from rfl,
    ← Multiset.map_map, Multiset.map_univ_val_equiv]

lemma exists_perm_of_map_eq {n : ℕ} (f g : Fin n → ℝ)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : Fin n ≃ Fin n, f = g ∘ e := by
  have h1 : List.Perm (List.ofFn f) (List.ofFn g) := by
    rw [Fin.univ_val_map, Fin.univ_val_map] at h
    exact Multiset.coe_eq_coe.mp h
  have hf := Tuple.monotone_sort f
  have hg := Tuple.monotone_sort g
  have hperm : List.Perm (List.ofFn (f ∘ Tuple.sort f)) (List.ofFn (g ∘ Tuple.sort g)) :=
    ((Tuple.sort f).ofFn_comp_perm f).trans (h1.trans ((Tuple.sort g).ofFn_comp_perm g).symm)
  have heq : f ∘ Tuple.sort f = g ∘ Tuple.sort g :=
    List.ofFn_injective (hperm.eq_of_pairwise' hf.sortedLE_ofFn.pairwise hg.sortedLE_ofFn.pairwise)
  refine ⟨(Tuple.sort f).symm.trans (Tuple.sort g), ?_⟩
  funext i
  have := congrFun heq ((Tuple.sort f).symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  simp only [Function.comp_apply, Equiv.trans_apply]
  exact this

end Spec

/-! ### The characteristic polynomial of `Z_0` -/

section CP
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k γ : ℕ}

/-- The image of `rel`. -/
noncomputable def Im (k γ : ℕ) : Finset (G k γ 1) := Finset.univ.image (rel (k := k) (γ := γ))

/-- The fibre of `rel` over `g`. -/
def fibG (g : G k γ 1) : Finset (Br k γ 1 × Br k γ 1) := Finset.univ.filter (fun x => rel x = g)

/-- The incidence matrix (scaled). -/
noncomputable def Cm (k γ : ℕ) : Matrix (Im k γ) (Br k γ 1 × Br k γ 1) ℝ :=
  fun g x => ((Fintype.card (Br k γ 1) : ℝ))⁻¹ * (if rel x = g.1 then 1 else 0)

lemma Z0_toC (π : G k γ 1 →* Matrix.orthogonalGroup ι ℝ)
    (h62 : FourLetter (fun x => (π x : Matrix ι ι ℝ))) :
    Zout (brOf π) 1 = toC ((Cm k γ)ᵀ * Cm k γ) := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  rw [Z0_apply π h62]
  simp only [toC, Matrix.map_apply, mul_apply, transpose_apply, Cm]
  congr 1
  rw [Finset.sum_coe_sort (Im k γ) (fun g => ((Fintype.card (Br k γ 1) : ℝ))⁻¹ *
    (if rel (a, a') = g then 1 else 0) * (((Fintype.card (Br k γ 1) : ℝ))⁻¹ *
    (if rel (b, b') = g then 1 else 0)))]
  have hmem : rel (a, a') ∈ Im k γ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [Finset.sum_eq_single_of_mem (rel (a, a')) hmem]
  · rw [if_pos rfl]
    by_cases h : rel (a, a') = rel (b, b')
    · rw [if_pos h, if_pos h.symm]; ring
    · rw [if_neg h, if_neg (Ne.symm h)]; ring
  · intro g _ hg
    simp [Ne.symm hg]

lemma CCt : Cm k γ * (Cm k γ)ᵀ = diagonal (fun g : Im k γ =>
    ((Fintype.card (Br k γ 1) : ℝ))⁻¹ ^ 2 * ((fibG g.1).card : ℝ)) := by
  ext g g'
  simp only [mul_apply, transpose_apply, Cm, diagonal_apply]
  by_cases hgg : g = g'
  · subst hgg
    rw [if_pos rfl, fibG, Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> ring
  · rw [if_neg hgg]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    have : ¬ (rel x = g.1 ∧ rel x = g'.1) := by
      rintro ⟨h1, h2⟩; exact hgg (Subtype.ext (h1.symm.trans h2))
    split_ifs <;> simp_all

lemma fibG_rel (x : Br k γ 1 × Br k γ 1) : fibG (rel x) = fib x := rfl

lemma fib_card_cases (x : Br k γ 1 × Br k γ 1) :
    (x.1 = x.2 ∧ (fib x).card = Fintype.card (Br k γ 1)) ∨
    (al x.1 ≠ al x.2 ∧ (fib x).card = 2) ∨
    (al x.1 = al x.2 ∧ x.1 ≠ x.2 ∧ (fib x).card = 1) := by
  by_cases h1 : x.1 = x.2
  · left; exact ⟨h1, fib_card_D x h1⟩
  · by_cases h2 : al x.1 = al x.2
    · right; right; exact ⟨h2, h1, fib_card_P x h2 h1⟩
    · right; left; exact ⟨h2, fib_card_O x h2⟩

lemma sum_fib (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ g ∈ (Im k γ).filter (fun g => Q (fibG g).card), (fibG g).card =
      (Finset.univ.filter (fun x : Br k γ 1 × Br k γ 1 => Q (fib x).card)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := rel)
    (t := (Im k γ).filter (fun g => Q (fibG g).card))]
  · refine Finset.sum_congr rfl (fun g hg => ?_)
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fibG]
    constructor
    · intro h
      refine ⟨?_, h⟩
      rw [Finset.mem_filter] at hg
      rw [← fibG_rel, h]; exact hg.2
    · intro h; exact h.2
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx ⊢
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by rw [fibG_rel]; exact hx⟩

lemma filter_fib_K (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    Finset.univ.filter (fun x : Br k γ 1 × Br k γ 1 => (fib x).card = Fintype.card (Br k γ 1)) =
      Finset.univ.filter (fun x : Br k γ 1 × Br k γ 1 => x.1 = x.2) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases fib_card_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact ⟨fun _ => h1, fun _ => h2⟩
  · rw [h2]; constructor
    · intro h; omega
    · intro h; rw [h] at h1; exact absurd rfl h1
  · rw [h3]; constructor
    · intro h; omega
    · intro h; exact absurd h h2

lemma filter_fib_2 (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    Finset.univ.filter (fun x : Br k γ 1 × Br k γ 1 => (fib x).card = 2) =
      Finset.univ.filter (fun x : Br k γ 1 × Br k γ 1 => al x.1 ≠ al x.2) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases fib_card_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h2]; constructor
    · intro h; omega
    · intro h; rw [h1] at h; exact absurd rfl h
  · exact ⟨fun _ => h1, fun _ => h2⟩
  · rw [h3]; constructor
    · intro h; omega
    · intro h; exact absurd h1 h

lemma filter_fib_1 (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    Finset.univ.filter (fun x : Br k γ 1 × Br k γ 1 => (fib x).card = 1) =
      Finset.univ.filter (fun x : Br k γ 1 × Br k γ 1 => al x.1 = al x.2 ∧ x.1 ≠ x.2) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases fib_card_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h2]; constructor
    · intro h; omega
    · intro h; exact absurd h1 h.2
  · rw [h2]; constructor
    · intro h; omega
    · intro h; exact absurd h.1 h1
  · exact ⟨fun _ => ⟨h1, h2⟩, fun _ => h3⟩

lemma Im_cases (g : G k γ 1) (hg : g ∈ Im k γ) :
    (fibG g).card = Fintype.card (Br k γ 1) ∨ (fibG g).card = 2 ∨ (fibG g).card = 1 := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hg
  rw [fibG_rel]
  rcases fib_card_cases x with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
  · left; exact h
  · right; left; exact h
  · right; right; exact h

lemma count_K (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    ((Im k γ).filter (fun g => (fibG g).card = Fintype.card (Br k γ 1))).card = 1 := by
  have h := sum_fib (k := k) (γ := γ) (fun v => v = Fintype.card (Br k γ 1))
  rw [Finset.sum_congr rfl (fun g hg => (Finset.mem_filter.mp hg).2), Finset.sum_const,
    smul_eq_mul, filter_fib_K hK, card_diag] at h
  have hpos : 0 < Fintype.card (Br k γ 1) := by omega
  exact (Nat.mul_eq_right hpos.ne').mp h

lemma count_2 (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    ((Im k γ).filter (fun g => (fibG g).card = 2)).card * 2 =
      Fintype.card (Br k γ 1) * Fintype.card (Br k γ 1) - Fintype.card (Br k γ 1) * (2 * k) := by
  have h := sum_fib (k := k) (γ := γ) (fun v => v = 2)
  rw [Finset.sum_congr rfl (fun g hg => (Finset.mem_filter.mp hg).2), Finset.sum_const,
    smul_eq_mul, filter_fib_2 hK, card_O] at h
  exact h

lemma count_1 (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    ((Im k γ).filter (fun g => (fibG g).card = 1)).card =
      Fintype.card (Br k γ 1) * (2 * k) - Fintype.card (Br k γ 1) := by
  have h := sum_fib (k := k) (γ := γ) (fun v => v = 1)
  rw [Finset.sum_congr rfl (fun g hg => (Finset.mem_filter.mp hg).2), Finset.sum_const,
    smul_eq_mul, mul_one, filter_fib_1 hK, card_P] at h
  exact h

lemma Im_split (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    ((Im k γ).filter (fun g => ¬ (fibG g).card = Fintype.card (Br k γ 1))).filter
        (fun g => (fibG g).card = 2) = (Im k γ).filter (fun g => (fibG g).card = 2) ∧
    ((Im k γ).filter (fun g => ¬ (fibG g).card = Fintype.card (Br k γ 1))).filter
        (fun g => ¬ (fibG g).card = 2) = (Im k γ).filter (fun g => (fibG g).card = 1) := by
  constructor
  · ext g
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  · ext g
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases Im_cases g h1 with h | h | h
      · exact absurd h h2
      · exact absurd h h3
      · exact ⟨h1, h⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, by omega⟩

lemma prod_Im {M : Type*} [CommMonoid M] (P : ℕ → M) (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    ∏ g ∈ Im k γ, P (fibG g).card =
      P (Fintype.card (Br k γ 1)) ^ ((Im k γ).filter
          (fun g => (fibG g).card = Fintype.card (Br k γ 1))).card *
        P 2 ^ ((Im k γ).filter (fun g => (fibG g).card = 2)).card *
        P 1 ^ ((Im k γ).filter (fun g => (fibG g).card = 1)).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Im k γ)
    (fun g => (fibG g).card = Fintype.card (Br k γ 1))]
  rw [← Finset.prod_filter_mul_prod_filter_not ((Im k γ).filter
    (fun g => ¬ (fibG g).card = Fintype.card (Br k γ 1))) (fun g => (fibG g).card = 2)]
  rw [(Im_split hK).1, (Im_split hK).2, mul_assoc]
  congr 1
  · rw [Finset.prod_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]),
      Finset.prod_const]
  · congr 1
    · rw [Finset.prod_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]),
        Finset.prod_const]
    · rw [Finset.prod_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]),
        Finset.prod_const]

lemma card_Im (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    (Im k γ).card = ((Im k γ).filter
          (fun g => (fibG g).card = Fintype.card (Br k γ 1))).card +
        ((Im k γ).filter (fun g => (fibG g).card = 2)).card +
        ((Im k γ).filter (fun g => (fibG g).card = 1)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Im k γ)
    (fun g => (fibG g).card = Fintype.card (Br k γ 1))
  have h2 := Finset.card_filter_add_card_filter_not (s := (Im k γ).filter
    (fun g => ¬ (fibG g).card = Fintype.card (Br k γ 1))) (fun g => (fibG g).card = 2)
  rw [(Im_split hK).1, (Im_split hK).2] at h2
  omega

lemma prod_vProf {M : Type*} [CommMonoid M] (P : ℝ → M) (hk : 1 ≤ k) (hγ : 2 ≤ γ) :
    ∏ i : Fin (Kof k γ * Kof k γ), P (vProf k γ i) =
      P (1 / (Kof k γ : ℝ)) * P (2 / (Kof k γ : ℝ) ^ 2) ^ (2 * (γ - 1) * γ * k ^ 2) *
        P (1 / (Kof k γ : ℝ) ^ 2) ^ (4 * γ * k ^ 2 - 2 * γ * k) *
        P 0 ^ (Kof k γ * Kof k γ - (2 * (γ - 1) * γ * k ^ 2 + (4 * γ * k ^ 2 - 2 * γ * k) + 1)) := by
  set a := 2 * (γ - 1) * γ * k ^ 2 with ha
  set b := 4 * γ * k ^ 2 - 2 * γ * k with hb
  set N := Kof k γ * Kof k γ with hN
  set K : ℝ := ((Kof k γ : ℕ) : ℝ) with hK
  set f : ℕ → M := fun n => P (if n = 0 then 1 / K else if n ≤ a then 2 / K ^ 2
    else if n ≤ a + b then 1 / K ^ 2 else 0) with hf
  have e0 : ∏ i : Fin N, P (vProf k γ i) = ∏ n ∈ Finset.range N, f n := by
    rw [← Fin.prod_univ_eq_prod_range f N]
    rfl
  have hab : a + b + 1 ≤ N := by
    obtain ⟨g, rfl⟩ : ∃ g, γ = g + 2 := ⟨γ - 2, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ha, hb, hN, Kof]
    have h1 : 2 * (g + 2) * (k' + 1) ≤ 4 * (g + 2) * (k' + 1) ^ 2 := by
      calc 2 * (g + 2) * (k' + 1) = 2 * (g + 2) * (k' + 1) * 1 := by ring
        _ ≤ 2 * (g + 2) * (k' + 1) * (2 * (k' + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * (g + 2) * (k' + 1) ^ 2 := by ring
    have h2 : (g + 2 - 1) = g + 1 := by omega
    rw [h2]
    zify [h1]
    have h3 : (0 : ℤ) ≤ (g + 1) * (g + 2) * (k' + 1) ^ 2 := by positivity
    have h4 : (1 : ℤ) ≤ (g + 2) * (k' + 1) := by nlinarith
    nlinarith
  rw [e0, ← Finset.prod_range_mul_prod_Ico f (show 1 ≤ N by omega),
    ← Finset.prod_Ico_consecutive f (show 1 ≤ a + 1 by omega) (show a + 1 ≤ N by omega),
    ← Finset.prod_Ico_consecutive f (show a + 1 ≤ a + b + 1 by omega) hab]
  have p1 : ∏ n ∈ Finset.range 1, f n = P (1 / K) := by simp [hf]
  have p2 : ∏ n ∈ Finset.Ico 1 (a + 1), f n = P (2 / K ^ 2) ^ a := by
    rw [Finset.prod_congr rfl (g := fun _ => P (2 / K ^ 2)), Finset.prod_const, Nat.card_Ico]
    · congr 1
    · intro n hn
      rw [Finset.mem_Ico] at hn
      simp only [hf]
      rw [if_neg (by omega), if_pos (by omega)]
  have p3 : ∏ n ∈ Finset.Ico (a + 1) (a + b + 1), f n = P (1 / K ^ 2) ^ b := by
    rw [Finset.prod_congr rfl (g := fun _ => P (1 / K ^ 2)), Finset.prod_const, Nat.card_Ico]
    · congr 1; omega
    · intro n hn
      rw [Finset.mem_Ico] at hn
      simp only [hf]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have p4 : ∏ n ∈ Finset.Ico (a + b + 1) N, f n = P 0 ^ (N - (a + b + 1)) := by
    rw [Finset.prod_congr rfl (g := fun _ => P 0), Finset.prod_const, Nat.card_Ico]
    intro n hn
    rw [Finset.mem_Ico] at hn
    simp only [hf]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [p1, p2, p3, p4]
  simp only [mul_assoc]
  rfl

lemma arith_n2 (hk : 1 ≤ k) (hγ : 2 ≤ γ) (n : ℕ)
    (h : n * 2 = (2 * γ * k) * (2 * γ * k) - (2 * γ * k) * (2 * k)) :
    n = 2 * (γ - 1) * γ * k ^ 2 := by
  obtain ⟨g, rfl⟩ : ∃ g, γ = g + 2 := ⟨γ - 2, by omega⟩
  have e : (2 * (g + 2) * k) * (2 * (g + 2) * k) - (2 * (g + 2) * k) * (2 * k) =
      2 * (2 * (g + 2 - 1) * (g + 2) * k ^ 2) := by
    have h2 : g + 2 - 1 = g + 1 := by omega
    rw [h2]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [e] at h
  omega

lemma arith_n3 (hk : 1 ≤ k) (hγ : 2 ≤ γ) (n : ℕ)
    (h : n = (2 * γ * k) * (2 * k) - 2 * γ * k) : n = 4 * γ * k ^ 2 - 2 * γ * k := by
  rw [h]
  congr 1
  ring

lemma arith_hab (hk : 1 ≤ k) (hγ : 2 ≤ γ) :
    2 * (γ - 1) * γ * k ^ 2 + (4 * γ * k ^ 2 - 2 * γ * k) + 1 ≤ Kof k γ * Kof k γ := by
  obtain ⟨g, rfl⟩ : ∃ g, γ = g + 2 := ⟨γ - 2, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Kof]
  have h1 : 2 * (g + 2) * (k' + 1) ≤ 4 * (g + 2) * (k' + 1) ^ 2 := by
    calc 2 * (g + 2) * (k' + 1) = 2 * (g + 2) * (k' + 1) * 1 := by ring
      _ ≤ 2 * (g + 2) * (k' + 1) * (2 * (k' + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (g + 2) * (k' + 1) ^ 2 := by ring
  have h2 : (g + 2 - 1) = g + 1 := by omega
  rw [h2]
  zify [h1]
  have h3 : (0 : ℤ) ≤ (g + 1) * (g + 2) * (k' + 1) ^ 2 := by positivity
  have h4 : (1 : ℤ) ≤ (g + 2) * (k' + 1) := by nlinarith
  nlinarith

/-- The characteristic polynomial of `Z_0` is that of `diag(v_{γ,K})`. -/
lemma charpoly_Cm (hk : 1 ≤ k) (hγ : 2 ≤ γ) :
    (toC ((Cm k γ)ᵀ * Cm k γ)).charpoly = ∏ i : Fin (Kof k γ * Kof k γ),
      (Polynomial.X - Polynomial.C ((vProf k γ i : ℝ) : ℂ)) := by
  classical
  set K' := Fintype.card (Br k γ 1) with hK'
  have hK'v : K' = 2 * γ * k := card_Br
  have hK3 : 3 ≤ K' := by rw [hK'v]; nlinarith
  have hKof : Kof k γ = K' := by rw [hK'v]; rfl
  set Q : ℝ → Polynomial ℂ := fun v => Polynomial.X - Polynomial.C ((v : ℝ) : ℂ) with hQ
  have hcomm := Matrix.charpoly_mul_comm' (toC (Cm k γ)ᵀ) (toC (Cm k γ))
  have h1 : toC ((Cm k γ)ᵀ * Cm k γ) = toC (Cm k γ)ᵀ * toC (Cm k γ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have h2 : toC (Cm k γ) * toC (Cm k γ)ᵀ = diagonal (fun g : Im k γ =>
      ((((K' : ℝ))⁻¹ ^ 2 * ((fibG g.1).card : ℝ) : ℝ) : ℂ)) := by
    have h2' : toC (Cm k γ) * toC (Cm k γ)ᵀ = toC (Cm k γ * (Cm k γ)ᵀ) :=
      (Matrix.map_mul (f := Complex.ofRealHom)).symm
    rw [h2']
    show (Cm k γ * (Cm k γ)ᵀ).map Complex.ofRealHom = _
    rw [CCt, Matrix.diagonal_map (by simp)]
    rfl
  have h3 : (toC (Cm k γ) * toC (Cm k γ)ᵀ).charpoly =
      ∏ g ∈ Im k γ, Q (((K' : ℝ))⁻¹ ^ 2 * ((fibG g).card : ℝ)) := by
    rw [h2, charpoly_diagonal]
    exact Finset.prod_coe_sort (Im k γ) (fun g => Q (((K' : ℝ))⁻¹ ^ 2 * ((fibG g).card : ℝ)))
  rw [h3, prod_Im (fun v : ℕ => Q (((K' : ℝ))⁻¹ ^ 2 * (v : ℝ))) hK3, count_K hK3] at hcomm
  rw [h1, prod_vProf Q hk hγ]
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card (Im k γ)) Polynomial.X_ne_zero)
  rw [hcomm]
  have hn2 := arith_n2 hk hγ ((Im k γ).filter (fun g => (fibG g).card = 2)).card
    (by rw [count_2 hK3, card_Br])
  have hn3 := arith_n3 hk hγ ((Im k γ).filter (fun g => (fibG g).card = 1)).card
    (by rw [count_1 hK3, card_Br])
  have hIm : Fintype.card (Im k γ) = 1 + 2 * (γ - 1) * γ * k ^ 2 + (4 * γ * k ^ 2 - 2 * γ * k) := by
    rw [Fintype.card_coe, card_Im hK3, count_K hK3, hn2, hn3]
  have hX : Fintype.card (Br k γ 1 × Br k γ 1) = Kof k γ * Kof k γ := by
    rw [Fintype.card_prod, hKof]
  have hab := arith_hab hk hγ
  rw [hn2, hn3, hIm, hX]
  have hQ0 : Q 0 = Polynomial.X := by simp [hQ]
  have hQK : Q (((K' : ℝ))⁻¹ ^ 2 * ((K' : ℕ) : ℝ)) = Q (1 / (Kof k γ : ℝ)) := by
    congr 1
    rw [hKof]
    have : (K' : ℝ) ≠ 0 := by exact_mod_cast (show K' ≠ 0 by omega)
    field_simp
  have hQ2 : Q (((K' : ℝ))⁻¹ ^ 2 * ((2 : ℕ) : ℝ)) = Q (2 / (Kof k γ : ℝ) ^ 2) := by
    congr 1; rw [hKof]; push_cast; ring
  have hQ1 : Q (((K' : ℝ))⁻¹ ^ 2 * ((1 : ℕ) : ℝ)) = Q (1 / (Kof k γ : ℝ) ^ 2) := by
    congr 1; rw [hKof]; push_cast; ring
  rw [hQK, hQ2, hQ1, hQ0, pow_one]
  set A := 2 * (γ - 1) * γ * k ^ 2
  set B := 4 * γ * k ^ 2 - 2 * γ * k
  set N := Kof k γ * Kof k γ
  have hN : N = (1 + A + B) + (N - (A + B + 1)) := by omega
  conv_lhs => rw [hN, pow_add]
  ring

end CP

lemma spec_eq {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℂ} (hA : A.IsHermitian) :
    spec A = hA.eigenvalues := by
  unfold spec; rw [dif_pos hA]

section Reindex
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma isState_reindex (e : X ≃ Y) {M : Matrix X X ℂ} (h : IsState M) :
    IsState (Matrix.reindex e e M) := by
  refine ⟨(Matrix.posSemidef_submatrix_equiv e.symm).mpr h.1, ?_⟩
  rw [← h.2]
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun x => M x x)

lemma eig_congr {A B : Matrix X X ℂ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues = hB.eigenvalues := by
  subst hAB; rfl

lemma traceNorm_reindex (e : X ≃ Y) (A : Matrix X X ℂ) :
    traceNorm (Matrix.reindex e e A) = traceNorm A := by
  have hmat : (Matrix.reindex e e A)ᴴ * Matrix.reindex e e A = Matrix.reindex e e (Aᴴ * A) := by
    simp only [Matrix.reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]
  have hB : (Matrix.reindex e e (Aᴴ * A)).IsHermitian := by
    rw [← hmat]; exact isHermitian_conjTranspose_mul_self _
  have h1 : sqSing (Matrix.reindex e e A) = hB.eigenvalues :=
    eig_congr hmat (isHermitian_conjTranspose_mul_self _) hB
  have h2 := eig_multiset_reindex (isHermitian_conjTranspose_mul_self A) e hB
  unfold traceNorm
  rw [h1]
  have e1 : ∑ j, Real.sqrt (hB.eigenvalues j) =
      (Multiset.map Real.sqrt (Multiset.map hB.eigenvalues Finset.univ.val)).sum := by
    rw [Multiset.map_map]; rfl
  have e2 : ∑ j, Real.sqrt (sqSing A j) =
      (Multiset.map Real.sqrt (Multiset.map (sqSing A) Finset.univ.val)).sum := by
    rw [Multiset.map_map]; rfl
  rw [e1, e2, h2]
  rfl

lemma spec_multiset_reindex (e : X ≃ Y) {M : Matrix X X ℂ} (hM : M.IsHermitian) :
    Multiset.map (spec (Matrix.reindex e e M)) Finset.univ.val =
      Multiset.map (spec M) Finset.univ.val := by
  have hB : (Matrix.reindex e e M).IsHermitian := by
    simp only [Matrix.reindex_apply]; exact hM.submatrix e.symm
  rw [spec_eq hB, spec_eq hM]
  exact eig_multiset_reindex hM e hB

lemma renyi1_reindex (e : X ≃ Y) {M : Matrix X X ℂ} (hM : M.IsHermitian) :
    renyi ((1 : ℝ) : WithTop ℝ) (Matrix.reindex e e M) = renyi ((1 : ℝ) : WithTop ℝ) M := by
  have h := spec_multiset_reindex e hM
  show (if (1 : ℝ) = 1 then ∑ i, Real.negMulLog (spec (Matrix.reindex e e M) i)
      else (1 - 1)⁻¹ * Real.log (∑ i, spec (Matrix.reindex e e M) i ^ (1 : ℝ))) =
    (if (1 : ℝ) = 1 then ∑ i, Real.negMulLog (spec M i)
      else (1 - 1)⁻¹ * Real.log (∑ i, spec M i ^ (1 : ℝ)))
  rw [if_pos rfl, if_pos rfl]
  have e1 : ∑ i, Real.negMulLog (spec (Matrix.reindex e e M) i) =
      (Multiset.map Real.negMulLog (Multiset.map (spec (Matrix.reindex e e M))
        Finset.univ.val)).sum := by rw [Multiset.map_map]; rfl
  have e2 : ∑ i, Real.negMulLog (spec M i) =
      (Multiset.map Real.negMulLog (Multiset.map (spec M) Finset.univ.val)).sum := by
    rw [Multiset.map_map]; rfl
  rw [e1, e2, h]

end Reindex
section VP
variable {k γ : ℕ}

lemma step_antitone (A B C : ℝ) (hAB : B ≤ A) (hBC : C ≤ B) (hC : 0 ≤ C) (a b n m : ℕ)
    (h : n ≤ m) :
    (if m = 0 then A else if m ≤ a then B else if m ≤ a + b then C else 0) ≤
      (if n = 0 then A else if n ≤ a then B else if n ≤ a + b then C else 0) := by
  split_ifs <;> first | linarith | omega

lemma arith_last (hk : 1 ≤ k) (hγ : 2 ≤ γ) :
    2 * (γ - 1) * γ * k ^ 2 + (4 * γ * k ^ 2 - 2 * γ * k) + 2 ≤ Kof k γ * Kof k γ := by
  obtain ⟨g, rfl⟩ : ∃ g, γ = g + 2 := ⟨γ - 2, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Kof]
  have h1 : 2 * (g + 2) * (k' + 1) ≤ 4 * (g + 2) * (k' + 1) ^ 2 := by
    calc 2 * (g + 2) * (k' + 1) = 2 * (g + 2) * (k' + 1) * 1 := by ring
      _ ≤ 2 * (g + 2) * (k' + 1) * (2 * (k' + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (g + 2) * (k' + 1) ^ 2 := by ring
  have h2 : (g + 2 - 1) = g + 1 := by omega
  rw [h2]
  zify [h1]
  have h3 : (0 : ℤ) ≤ (g + 1) * (g + 2) * (k' + 1) ^ 2 := by positivity
  have h4 : (2 : ℤ) ≤ (g + 2) * (k' + 1) := by nlinarith
  nlinarith

lemma Kof_ge (hk : 1 ≤ k) (hγ : 2 ≤ γ) : (4 : ℝ) ≤ (Kof k γ : ℝ) := by
  unfold Kof
  have : 4 ≤ 2 * γ * k := by nlinarith
  exact_mod_cast this

lemma vProf_antitone (hk : 1 ≤ k) (hγ : 2 ≤ γ) : Antitone (vProf k γ) := by
  intro i j hij
  have hK := Kof_ge hk hγ
  have hKpos : (0 : ℝ) < Kof k γ := by linarith
  unfold vProf
  apply step_antitone
  · rw [div_le_div_iff₀ (by positivity) hKpos]; nlinarith
  · exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · positivity
  · exact hij

lemma vProf_nonneg (i : Fin (Kof k γ * Kof k γ)) : 0 ≤ vProf k γ i := by
  unfold vProf
  split_ifs <;> positivity

end VP

/-! ### General `r` -/

section General
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k γ r : ℕ}

/-- The `β`-th block of a branch label. -/
def blk (s : Br k γ r) (β : Fin r) : Br k γ 1 := fun _ => s β

/-- The relative product for general `r`. -/
def relR (x : Br k γ r × Br k γ r) : G k γ r := gs x.1 * (gs x.2)⁻¹

lemma relR_apply (x : Br k γ r × Br k γ r) (α : Fin γ) (β : Fin r) :
    relR x (α, β) = rel (blk x.1 β, blk x.2 β) (α, 0) := by
  unfold relR rel
  simp only [Pi.mul_apply, Pi.inv_apply]
  rfl

lemma relR_eq_iff (x y : Br k γ r × Br k γ r) :
    relR x = relR y ↔ ∀ β, rel (blk x.1 β, blk x.2 β) = rel (blk y.1 β, blk y.2 β) := by
  constructor
  · intro h β
    apply rel_ext
    intro α
    rw [← relR_apply, ← relR_apply, h]
  · intro h
    funext l
    obtain ⟨α, β⟩ := l
    rw [relR_apply, relR_apply, h β]

lemma norm_gs_le_R (s : Br k γ r) (l : Leg γ r) : (gs s l).norm ≤ 1 := by
  unfold gs
  split_ifs
  · unfold letterElt
    split_ifs
    · rw [FreeGroup.norm_inv_eq, FreeGroup.norm_of]
    · rw [FreeGroup.norm_of]
  · simp [FreeGroup.norm_eq_zero.mpr rfl]

lemma brOf_transpose_R (π : G k γ r →* Matrix.orthogonalGroup ι ℝ) (g : G k γ r) :
    ((π g : Matrix ι ι ℝ))ᵀ = (π g⁻¹ : Matrix ι ι ℝ) := by
  rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]

lemma Z0R_apply (π : G k γ r →* Matrix.orthogonalGroup ι ℝ)
    (h62 : FourLetter (fun x => (π x : Matrix ι ι ℝ))) (a a' b b' : Br k γ r) :
    Zout (brOf π) 1 (a, a') (b, b') =
      ((((Fintype.card (Br k γ r) : ℝ))⁻¹ ^ 2 *
        (if relR (a, a') = relR (b, b') then 1 else 0) : ℝ) : ℂ) := by
  rw [Zout_apply]
  congr 1
  simp only [Matrix.mul_one, Matrix.one_mul, sub_self, Matrix.zero_apply, mul_zero, ite_self,
    add_zero]
  set D := Fintype.card (Br k γ r)
  have e1 : ∑ i, ∑ j, ((D : ℝ)⁻¹ * ((brOf π b)ᵀ * brOf π a) j i) *
      ((D : ℝ)⁻¹ * ((brOf π b')ᵀ * brOf π a') j i) =
      (D : ℝ)⁻¹ ^ 2 * ((brOf π b)ᵀ * brOf π a * ((brOf π b')ᵀ * brOf π a')ᵀ).trace := by
    rw [← dsum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [e1]
  have e2 : (brOf π b)ᵀ * brOf π a * ((brOf π b')ᵀ * brOf π a')ᵀ =
      (π ((gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b') : Matrix ι ι ℝ) := by
    simp only [brOf, transpose_mul, transpose_transpose, brOf_transpose_R, map_mul,
      Submonoid.coe_mul, Matrix.mul_assoc, inv_inv]
  rw [e2]
  have hnorm : ∀ l, (((gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b') l).norm ≤ 4 := by
    intro l
    simp only [Pi.mul_apply, Pi.inv_apply]
    have h1 := norm_gs_le_R b l
    have h2 := norm_gs_le_R a l
    have h3 := norm_gs_le_R a' l
    have h4 := norm_gs_le_R b' l
    calc _ ≤ ((gs b l)⁻¹ * gs a l * (gs a' l)⁻¹).norm + (gs b' l).norm := FreeGroup.norm_mul_le _ _
      _ ≤ ((gs b l)⁻¹ * gs a l).norm + ((gs a' l)⁻¹).norm + (gs b' l).norm := by
          gcongr; exact FreeGroup.norm_mul_le _ _
      _ ≤ ((gs b l)⁻¹).norm + (gs a l).norm + ((gs a' l)⁻¹).norm + (gs b' l).norm := by
          gcongr; exact FreeGroup.norm_mul_le _ _
      _ ≤ 4 := by rw [FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq]; omega
  have h := h62 _ hnorm
  simp only at h
  have hiff : (gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b' = 1 ↔ relR (a, a') = relR (b, b') := by
    unfold relR
    constructor
    · intro hx
      calc gs a * (gs a')⁻¹ = gs b * ((gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b') * (gs b')⁻¹ := by group
        _ = gs b * (gs b')⁻¹ := by rw [hx]; group
    · intro hx
      calc (gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b' = (gs b)⁻¹ * (gs a * (gs a')⁻¹) * gs b' := by group
        _ = 1 := by rw [hx]; group
  unfold ntr at h
  rw [show (Fintype.card ι : ℝ)⁻¹ * ((D : ℝ)⁻¹ ^ 2 *
      ((π ((gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b') : Matrix ι ι ℝ)).trace) =
      (D : ℝ)⁻¹ ^ 2 * ((Fintype.card ι : ℝ)⁻¹ *
      ((π ((gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b') : Matrix ι ι ℝ)).trace) by ring, h]
  by_cases hx : (gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b' = 1
  · rw [if_pos hx, if_pos (hiff.mp hx)]
  · rw [if_neg hx, if_neg (fun h' => hx (hiff.mpr h'))]

lemma CtC_apply (u v : Br k γ 1 × Br k γ 1) :
    ((Cm k γ)ᵀ * Cm k γ) u v =
      ((Fintype.card (Br k γ 1) : ℝ))⁻¹ ^ 2 * (if rel u = rel v then 1 else 0) := by
  simp only [mul_apply, transpose_apply, Cm]
  rw [Finset.sum_coe_sort (Im k γ) (fun g => ((Fintype.card (Br k γ 1) : ℝ))⁻¹ *
    (if rel u = g then 1 else 0) * (((Fintype.card (Br k γ 1) : ℝ))⁻¹ *
    (if rel v = g then 1 else 0)))]
  have hmem : rel u ∈ Im k γ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [Finset.sum_eq_single_of_mem (rel u) hmem]
  · rw [if_pos rfl]
    by_cases h : rel u = rel v
    · rw [if_pos h, if_pos h.symm]; ring
    · rw [if_neg h, if_neg (Ne.symm h)]; ring
  · intro g _ hg
    simp [Ne.symm hg]

end General

/-! ### Tensor powers -/

section PK
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The `r`-fold Kronecker power, indexed by `Fin r → n`. -/
def pk (r : ℕ) (A : Matrix n n ℂ) : Matrix (Fin r → n) (Fin r → n) ℂ :=
  fun i j => ∏ β, A (i β) (j β)

lemma charpoly_pk (r : ℕ) {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (pk r A).charpoly = ∏ i : Fin r → n,
      (Polynomial.X - Polynomial.C (((∏ β, hA.eigenvalues (i β) : ℝ)) : ℂ)) := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hspec : A = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  set Ur : Matrix (Fin r → n) (Fin r → n) ℂ := fun i j => ∏ β, U (i β) (j β) with hUr
  set Dr : Matrix (Fin r → n) (Fin r → n) ℂ :=
    diagonal (fun i => (((∏ β, hA.eigenvalues (i β) : ℝ)) : ℂ)) with hDr
  have hentry : ∀ a b : n, A a b = ∑ m, U a m * ((hA.eigenvalues m : ℝ) : ℂ) * star (U b m) := by
    intro a b
    conv_lhs => rw [hspec]
    simp only [mul_apply, diagonal_apply, Function.comp_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, star_apply, RCLike.ofReal_eq_complex_ofReal]
  have h1 : ∀ i l, (Ur * Dr) i l = Ur i l * (((∏ β, hA.eigenvalues (l β) : ℝ)) : ℂ) := by
    intro i l; rw [hDr, mul_diagonal]
  have hpk : pk r A = Ur * Dr * star Ur := by
    ext i j
    rw [mul_apply]
    simp only [h1, Matrix.star_apply]
    simp only [hUr, pk, hentry]
    rw [← Finset.sum_prod_piFinset (Finset.univ : Finset n)
      (fun β m => U (i β) m * ((hA.eigenvalues m : ℝ) : ℂ) * star (U (j β) m)),
      Fintype.piFinset_univ]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [star_prod]
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hUrU : star Ur * Ur = 1 := by
    ext i j
    rw [mul_apply]
    simp only [Matrix.star_apply]
    simp only [hUr, star_prod]
    have : ∀ β, ∑ m, star (U m (i β)) * U m (j β) = if i β = j β then 1 else 0 := by
      intro β
      have := congrFun (congrFun hUU (i β)) (j β)
      simp only [mul_apply, star_apply, one_apply] at this
      exact this
    have e : ∑ l : Fin r → n, (∏ β, star (U (l β) (i β))) * ∏ β, U (l β) (j β) =
        ∏ β, ∑ m, star (U m (i β)) * U m (j β) := by
      rw [← Finset.sum_prod_piFinset (Finset.univ : Finset n)
        (fun β m => star (U m (i β)) * U m (j β)), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [← Finset.prod_mul_distrib]
    rw [e]
    simp only [this, one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      obtain ⟨β, hβ⟩ : ∃ β, i β ≠ j β := by
        by_contra hh; push_neg at hh; exact hij (funext hh)
      exact Finset.prod_eq_zero (Finset.mem_univ β) (if_neg hβ)
  rw [hpk, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUrU, Matrix.one_mul, hDr,
    charpoly_diagonal]

end PK

lemma card_filter_lt {b : ℕ} (j : ℕ) (hj : j ≤ b) :
    (Finset.univ.filter (fun i : Fin b => i.val < j)).card = j := by
  have : (Finset.univ.filter (fun i : Fin b => i.val < j)).map Fin.valEmbedding =
      Finset.range j := by
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hv; exact ⟨⟨v, by omega⟩, hv, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]


lemma arith_M {k γ : ℕ} (hk : 1 ≤ k) (hγ : 2 ≤ γ) :
    2 * (γ - 1) * γ * k ^ 2 + (4 * γ * k ^ 2 - 2 * γ * k) + 1 = MProf k γ := by
  unfold MProf
  obtain ⟨g, rfl⟩ : ∃ g, γ = g + 2 := ⟨γ - 2, by omega⟩
  have h1 : 2 * (g + 2) * k ≤ 4 * (g + 2) * k ^ 2 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · calc 2 * (g + 2) * k = 2 * (g + 2) * k * 1 := by ring
        _ ≤ 2 * (g + 2) * k * (2 * k) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * (g + 2) * k ^ 2 := by ring
  have h2 : 2 * (g + 2) * k ≤ 2 * (g + 2 + 1) * (g + 2) * k ^ 2 := by
    calc 2 * (g + 2) * k ≤ 4 * (g + 2) * k ^ 2 := h1
      _ = (2 * 2) * ((g + 2) * k ^ 2) := by ring
      _ ≤ (2 * (g + 2 + 1)) * ((g + 2) * k ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (g + 2 + 1) * (g + 2) * k ^ 2 := by ring
  have h3 : g + 2 - 1 = g + 1 := by omega
  rw [h3]
  zify [h1, h2]
  ring

end P43

open P43 in
/-- **Proposition 4.3 (Exact unfiltered Bell profile)**, arXiv:2610.06533v1, p. 16.
If the real orthogonal representation `π : G → O(n)` satisfies the four-letter condition (62), then
`λ(Z₀) = v_{γ,K}^{⊗r}` and `rank Z₀ = M_{γ,K}^r` (63), where `Z₀ = Φ₀^{⊗2}(Ωₙ)`, `Φ₀ = Φ_{Iₙ}`.
The spectral identity is the equality of the multiset of the `D²` eigenvalues of `Z₀` with the
multiset of the `K^{2r}` entries of `v_{γ,K}^{⊗r}` (zeros included). -/
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k γ r : ℕ) (hk : 1 ≤ k) (hγ : 2 ≤ γ) (hr : 1 ≤ r)
    (π : G k γ r →* Matrix.orthogonalGroup ι ℝ)
    (h62 : FourLetter (fun x => (π x : Matrix ι ι ℝ))) :
    Multiset.map (spec (Zout (brOf π) 1)) Finset.univ.val =
        Multiset.map (vecPow (vProf k γ) r) Finset.univ.val ∧
      (Zout (brOf π) 1).rank = MProf k γ ^ r := by
  classical
  set K1 := Fintype.card (Br k γ 1) with hK1
  have hK1v : K1 = Kof k γ := by rw [hK1, card_Br]; rfl
  have hD : Fintype.card (Br k γ r) = K1 ^ r := by
    rw [hK1]; simp [Fintype.card_fun, Fintype.card_prod]
  -- the block matrix
  set Zb : Matrix (Br k γ 1 × Br k γ 1) (Br k γ 1 × Br k γ 1) ℂ := toC ((Cm k γ)ᵀ * Cm k γ)
    with hZb
  have hZbh : Zb.IsHermitian := by
    ext u v
    simp only [hZb, conjTranspose_apply, toC, Matrix.map_apply, RCLike.star_def,
      Complex.conj_ofReal, CtC_apply]
    congr 1
    by_cases h : rel u = rel v
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  -- the block equivalence
  let Φ : Br k γ r × Br k γ r ≃ (Fin r → Br k γ 1 × Br k γ 1) :=
    { toFun := fun x β => (blk x.1 β, blk x.2 β)
      invFun := fun y => (fun β => (y β).1 0, fun β => (y β).2 0)
      left_inv := fun x => rfl
      right_inv := fun y => by
        funext β
        refine Prod.ext (br_ext rfl) (br_ext rfl) }
  have hΦ : ∀ x β, Φ x β = (blk x.1 β, blk x.2 β) := fun _ _ => rfl
  have hZ : Zout (brOf π) 1 = Matrix.reindex Φ.symm Φ.symm (pk r Zb) := by
    ext ⟨a, a'⟩ ⟨b, b'⟩
    rw [Z0R_apply π h62, Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [Equiv.symm_symm, pk, hZb, toC, Matrix.map_apply, CtC_apply, hΦ]
    rw [← Complex.ofReal_prod]
    congr 1
    rw [hD]
    by_cases h : relR (a, a') = relR (b, b')
    · rw [if_pos h]
      have h' := (relR_eq_iff (a, a') (b, b')).mp h
      rw [Finset.prod_congr rfl (fun β _ => by rw [if_pos (h' β), mul_one]), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, mul_one]
      push_cast
      rw [← inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    · rw [if_neg h, mul_zero]
      have h' : ¬ ∀ β, rel (blk a β, blk a' β) = rel (blk b β, blk b' β) :=
        fun hh => h ((relR_eq_iff (a, a') (b, b')).mpr hh)
      push_neg at h'
      obtain ⟨β, hβ⟩ := h'
      exact (Finset.prod_eq_zero (Finset.mem_univ β) (by
        show _ * (if rel (blk a β, blk a' β) = rel (blk b β, blk b' β) then (1 : ℝ) else 0) = 0
        rw [if_neg hβ, mul_zero])).symm
  -- spectrum of the block matrix
  have hcardB : Fintype.card (Br k γ 1 × Br k γ 1) = Fintype.card (Fin (Kof k γ * Kof k γ)) := by
    rw [Fintype.card_prod, Fintype.card_fin, ← hK1, hK1v]
  set E0 := Fintype.equivOfCardEq hcardB with hE0
  have hcpb : Zb.charpoly = ∏ u : Br k γ 1 × Br k γ 1,
      (Polynomial.X - Polynomial.C ((vProf k γ (E0 u) : ℝ) : ℂ)) := by
    rw [hZb, charpoly_Cm hk hγ]
    exact (Equiv.prod_comp E0 (fun i => Polynomial.X - Polynomial.C ((vProf k γ i : ℝ) : ℂ))).symm
  have hmb := eig_multiset_of_charpoly hZbh (fun u => vProf k γ (E0 u)) hcpb
  have hmb' : Multiset.map (hZbh.eigenvalues ∘ E0.symm) Finset.univ.val =
      Multiset.map (vProf k γ) Finset.univ.val := by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv, hmb,
      show (fun u => vProf k γ (E0 u)) = vProf k γ ∘ E0 from rfl, ← Multiset.map_map,
      Multiset.map_univ_val_equiv]
  obtain ⟨e, he⟩ := exists_perm_of_map_eq _ _ hmb'
  set E1 := E0.trans e with hE1
  have hE1v : ∀ u, hZbh.eigenvalues u = vProf k γ (E1 u) := by
    intro u
    have := congrFun he (E0 u)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
    rw [this]; rfl
  -- the characteristic polynomial of `Z_0`
  set Ψ : Br k γ r × Br k γ r ≃ (Fin r → Fin (Kof k γ * Kof k γ)) :=
    Φ.trans (Equiv.arrowCongr (Equiv.refl (Fin r)) E1) with hΨ
  have hcp : (Zout (brOf π) 1).charpoly = ∏ x : Br k γ r × Br k γ r,
      (Polynomial.X - Polynomial.C ((vecPow (vProf k γ) r (Ψ x) : ℝ) : ℂ)) := by
    rw [hZ, Matrix.charpoly_reindex]
    have h1 : (pk r Zb).charpoly = ∏ i : Fin r → Br k γ 1 × Br k γ 1,
        (Polynomial.X - Polynomial.C (((∏ β, hZbh.eigenvalues (i β) : ℝ)) : ℂ)) := by
      convert charpoly_pk r hZbh
    rw [h1, ← Equiv.prod_comp Φ.symm]
    refine Finset.prod_congr rfl (fun x _ => ?_)
    congr 3
    simp only [vecPow, hΨ, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm,
      Equiv.coe_refl, Function.comp_apply, id]
    refine Finset.prod_congr rfl (fun β _ => ?_)
    rw [hE1v, Equiv.apply_symm_apply]
  have hZh : (Zout (brOf π) 1).IsHermitian := by
    rw [hZ]; simp only [Matrix.reindex_apply]
    have hpkh : (pk r Zb).IsHermitian := by
      ext i j
      simp only [pk, conjTranspose_apply, star_prod]
      refine Finset.prod_congr rfl (fun β _ => ?_)
      have := congrFun (congrFun hZbh (i β)) (j β)
      simpa [conjTranspose_apply] using this
    exact hpkh.submatrix _
  have hmZ := eig_multiset_of_charpoly hZh _ hcp
  have hmZ' : Multiset.map (spec (Zout (brOf π) 1)) Finset.univ.val =
      Multiset.map (vecPow (vProf k γ) r) Finset.univ.val := by
    rw [spec_eq hZh, hmZ, show (fun x => vecPow (vProf k γ) r (Ψ x)) = vecPow (vProf k γ) r ∘ Ψ
      from rfl, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  refine ⟨hmZ', ?_⟩
  -- the rank
  rw [hZh.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hc1 : (Finset.univ.filter (fun x => hZh.eigenvalues x ≠ 0)).card =
      (Multiset.filter (fun t => t ≠ 0) (Multiset.map hZh.eigenvalues Finset.univ.val)).card := by
    rw [Multiset.filter_map, Multiset.card_map]; rfl
  rw [hc1, ← spec_eq hZh, hmZ', Multiset.filter_map, Multiset.card_map]
  show (Finset.univ.filter (fun j => vecPow (vProf k γ) r j ≠ 0)).card = _
  have hS : Finset.univ.filter (fun j : Fin r → Fin (Kof k γ * Kof k γ) =>
      vecPow (vProf k γ) r j ≠ 0) = Fintype.piFinset (fun _ => Finset.univ.filter
        (fun i : Fin (Kof k γ * Kof k γ) => vProf k γ i ≠ 0)) := by
    ext j
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, vecPow]
    rw [Finset.prod_ne_zero_iff]
    exact ⟨fun h a => h a (Finset.mem_univ a), fun h a _ => h a⟩
  rw [hS, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hv : Finset.univ.filter (fun i : Fin (Kof k γ * Kof k γ) => vProf k γ i ≠ 0) =
      Finset.univ.filter (fun i : Fin (Kof k γ * Kof k γ) =>
        i.val < 2 * (γ - 1) * γ * k ^ 2 + (4 * γ * k ^ 2 - 2 * γ * k) + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hK := Kof_ge hk hγ
    unfold vProf
    simp only
    split_ifs with h1 h2 h3
    · constructor
      · intro _; omega
      · intro _; positivity
    · constructor
      · intro _; omega
      · intro _; positivity
    · constructor
      · intro _; omega
      · intro _; positivity
    · constructor
      · intro hh; exact absurd rfl hh
      · intro hh; omega
  rw [hv, card_filter_lt _ (by have := arith_last hk hγ; omega), arith_M hk hγ]
