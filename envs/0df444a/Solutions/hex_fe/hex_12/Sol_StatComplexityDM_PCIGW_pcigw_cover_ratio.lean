-- Prove2me | solution 1 for StatComplexityDM.PCIGW.pcigw_cover_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:47:04.139671+00:00
-- url     : https://prove2.me/submissions/811644e4-b02d-40cb-aa55-e39a925805b9

import Mathlib
import Definitions.hex_ef.hex_a3.Def_StatComplexityDM_PCIGW_Algorithm

set_option autoImplicit false

open StatComplexityDM.PCIGW

private theorem weightedCoverRatio {α : Type*} (support : Finset α)
    (i j : α) (g occ : α → ℝ) (C η lam : ℝ)
    (hi : i ∈ support) (hg : ∀ x ∈ support, 0 ≤ g x)
    (ho : ∀ x ∈ support, 0 ≤ occ x) (hoj : 0 ≤ occ j) (hgj : 0 ≤ g j)
    (hη : 0 < η) (hlam : 0 < lam) (hlamC : lam ≤ C)
    (hcover : occ j * (C + η * g i) ≤ occ i * (C + η * g j)) :
    occ j ≤ (∑ x ∈ support, (1 / (lam + η * g x)) * occ x) * (C + η * g j) := by
  classical
  have hden : 0 < lam + η * g i :=
    add_pos_of_pos_of_nonneg hlam (mul_nonneg hη.le (hg i hi))
  have hC : 0 ≤ C := hlam.le.trans hlamC
  have hfactor : 0 ≤ C + η * g j := add_nonneg hC (mul_nonneg hη.le hgj)
  have hsingle : (1 / (lam + η * g i)) * occ i ≤
      ∑ x ∈ support, (1 / (lam + η * g x)) * occ x := by
    apply Finset.single_le_sum _ hi
    intro x hx
    exact mul_nonneg
      (div_nonneg zero_le_one (add_nonneg hlam.le (mul_nonneg hη.le (hg x hx))))
      (ho x hx)
  have hdenle : lam + η * g i ≤ C + η * g i := by linarith
  have hcross : occ j * (lam + η * g i) ≤ occ i * (C + η * g j) :=
    (mul_le_mul_of_nonneg_left hdenle hoj).trans hcover
  calc
    occ j ≤ (occ i * (C + η * g j)) / (lam + η * g i) :=
      (le_div_iff₀ hden).2 hcross
    _ = ((1 / (lam + η * g i)) * occ i) * (C + η * g j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsingle hfactor

private theorem occupancy_nonneg {S A W : Type*}
    [Fintype S] [Fintype A] [Fintype W]
    (H : ℕ) (d1 : S → ℝ) (M : StatComplexityDM.TabularPS.TabMDP S A W H)
    (π : StatComplexityDM.TabularPS.Policy S A H)
    (hd1 : StatComplexityDM.LowerBound.IsDist d1)
    (hM : StatComplexityDM.TabularPS.IsTabMDP M)
    (hπ : StatComplexityDM.TabularPS.IsPolicy π)
    (h : Fin H) (s : S) (a : A) :
    0 ≤ StatComplexityDM.TabularPS.occ d1 M π h s a := by
  classical
  have hn : ∀ τ j, 0 ≤ StatComplexityDM.TabularPS.nextWeight M τ j := by
    intro τ j
    unfold StatComplexityDM.TabularPS.nextWeight
    split_ifs with hj
    · exact (hM.1 j (τ j).1 (τ j).2.1).1 _
    · exact zero_le_one
  have ht : ∀ τ, 0 ≤ StatComplexityDM.TabularPS.trajLaw d1 M π τ := by
    intro τ
    unfold StatComplexityDM.TabularPS.trajLaw
    apply Finset.prod_nonneg
    intro j _
    have hd : 0 ≤ (if j.val = 0 then d1 (τ j).1 else 1) := by
      split_ifs
      · exact hd1.1 _
      · exact zero_le_one
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hd ((hπ j (τ j).1).1 _))
        ((hM.2 j (τ j).1 (τ j).2.1).1 _)) (hn τ j)
  unfold StatComplexityDM.TabularPS.occ
  apply Finset.sum_nonneg
  intro τ _
  split_ifs
  · exact ht τ
  · exact le_rfl

theorem solution {S A W : Type*}
    [Fintype S] [Fintype A] [Fintype W]
    [Nonempty S] [Nonempty A] [Nonempty W]
    (H : ℕ) (hH : 1 ≤ H) (d1 : S → ℝ) (rv : W → ℝ)
    (Mbar M : StatComplexityDM.TabularPS.TabMDP S A W H)
    (piStar : StatComplexityDM.TabularPS.TabMDP S A W H → StatComplexityDM.TabularPS.Policy S A H)
    (η lam : ℝ) (cover : Fin H → S → A → StatComplexityDM.TabularPS.Policy S A H)
    (hd1 : StatComplexityDM.LowerBound.IsDist d1)
    (hMbar : StatComplexityDM.TabularPS.IsTabMDP Mbar ∧ RewardsNormalized d1 rv Mbar)
    (hM : StatComplexityDM.TabularPS.IsTabMDP M ∧ RewardsNormalized d1 rv M)
    (hpiStar : IsOptimalSelector d1 rv piStar)
    (hη : 0 < η) (halg : IsPCIGW d1 rv Mbar piStar η cover lam)
    (hlam : lam ≤ 2 * (H : ℝ) * Fintype.card S * Fintype.card A)
    (h : Fin H) (s : S) (a : A) :
    StatComplexityDM.TabularPS.occ d1 Mbar (piStar M) h s a ≤
      (∑ π ∈ pcigwPsi Mbar piStar cover,
        pcigwWeight d1 rv Mbar piStar η lam π * StatComplexityDM.TabularPS.occ d1 Mbar π h s a) *
      (2 * (H : ℝ) * Fintype.card S * Fintype.card A +
        η * gapBar d1 rv Mbar piStar (piStar M)) := by
  classical
  have hpM : StatComplexityDM.TabularPS.IsPolicy (piStar M) :=
    (hpiStar M hM.1 hM.2).1
  have hpol : ∀ π ∈ pcigwPsi Mbar piStar cover,
      StatComplexityDM.TabularPS.IsPolicy π := by
    intro π hπ
    change π ∈ (Finset.univ.image
      (fun x : Fin H × S × A => cover x.1 x.2.1 x.2.2)) ∪ {piStar Mbar} at hπ
    rcases Finset.mem_union.mp hπ with hc | hb
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
      exact halg.1.1 x.1 x.2.1 x.2.2
    · have heq : π = piStar Mbar := Finset.mem_singleton.mp hb
      rw [heq]
      exact (hpiStar Mbar hMbar.1 hMbar.2).1
  have hgap : ∀ π ∈ pcigwPsi Mbar piStar cover,
      0 ≤ gapBar d1 rv Mbar piStar π := by
    intro π hπ
    exact sub_nonneg.mpr ((hpiStar Mbar hMbar.1 hMbar.2).2 π (hpol π hπ))
  have hmem : cover h s a ∈ pcigwPsi Mbar piStar cover := by
    change cover h s a ∈ (Finset.univ.image
      (fun x : Fin H × S × A => cover x.1 x.2.1 x.2.2)) ∪ {piStar Mbar}
    apply Finset.mem_union.mpr
    left
    exact Finset.mem_image.mpr ⟨(h, s, a), Finset.mem_univ _, rfl⟩
  exact weightedCoverRatio (pcigwPsi Mbar piStar cover) (cover h s a) (piStar M)
    (gapBar d1 rv Mbar piStar)
    (fun π => StatComplexityDM.TabularPS.occ d1 Mbar π h s a)
    (2 * (H : ℝ) * Fintype.card S * Fintype.card A) η lam
    hmem hgap
    (fun π hπ => occupancy_nonneg H d1 Mbar π hd1 hMbar.1 (hpol π hπ) h s a)
    (occupancy_nonneg H d1 Mbar (piStar M) hd1 hMbar.1 hpM h s a)
    (sub_nonneg.mpr ((hpiStar Mbar hMbar.1 hMbar.2).2 (piStar M) hpM))
    hη halg.2.1 hlam (halg.1.2 h s a (piStar M) hpM)
