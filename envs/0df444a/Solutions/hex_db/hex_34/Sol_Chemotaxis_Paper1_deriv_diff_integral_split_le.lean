-- Prove2me | solution 1 for Chemotaxis.Paper1.deriv_diff_integral_split_le
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:58:36.904213+00:00
-- url     : https://prove2.me/submissions/1a53a8c6-f14d-40d8-8ad8-2c426854c3d2

import Definitions.hex_c2.hex_45.Def_Chemotaxis_Paper1_WaveFrozenEllipticDep
import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Upper-tail bound: for `R' ≤ x`, `∫_{y > R'... }`... we instead bound the
right tail `∫_{y ≥ R'} e^{-|x-y|}` for `x ≤ R'`.  Here `x ≤ y` so
`|x-y| = y-x`, and `e^{-(y-x)} = e^{x}·e^{-y}`. -/
theorem exp_neg_abs_sub_Ici_le {x R' : ℝ} (hxR' : x ≤ R') :
    ∫ y in Ici R', Real.exp (-|x - y|) ≤ Real.exp x * Real.exp (-R') := by
  have hsub : ∫ y in Ici R', Real.exp (-|x - y|)
            = ∫ y in Ici R', Real.exp x * Real.exp (-1 * y) := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro y hy
    have hyR' : R' ≤ y := hy
    have hxy : x ≤ y := le_trans hxR' hyR'
    change Real.exp (-|x - y|) = Real.exp x * Real.exp (-1 * y)
    have habs : |x - y| = y - x := by rw [abs_of_nonpos (by linarith)]; ring
    rw [habs, show -(y - x) = x + (-1) * y by ring, Real.exp_add]
  rw [hsub, integral_const_mul]
  have hIci : ∫ y in Ici R', Real.exp (-1 * y) = ∫ y in Ioi R', Real.exp (-1 * y) := by
    rw [← integral_Ici_eq_integral_Ioi]
  rw [hIci, integral_exp_mul_Ioi (a := -1) (by norm_num) R']
  rw [show (-Real.exp (-1 * R') / -1) = Real.exp (-R') by rw [neg_div_neg_eq, div_one]; ring_nf]
/-- Lower-tail bound: for `x ≤ R'`... symmetric, the left tail
`∫_{y ≤ -R'} e^{-|x-y|}` for `-R' ≤ x`.  Here `y ≤ x` so `|x-y| = x-y`,
`e^{-(x-y)} = e^{-x}·e^{y}`. -/
theorem exp_neg_abs_sub_Iic_le {x R' : ℝ} (hxR' : -R' ≤ x) :
    ∫ y in Iic (-R'), Real.exp (-|x - y|) ≤ Real.exp (-x) * Real.exp (-R') := by
  have hsub : ∫ y in Iic (-R'), Real.exp (-|x - y|)
            = ∫ y in Iic (-R'), Real.exp (-x) * Real.exp (1 * y) := by
    apply setIntegral_congr_fun measurableSet_Iic
    intro y hy
    have hyR' : y ≤ -R' := hy
    have hyx : y ≤ x := le_trans hyR' hxR'
    change Real.exp (-|x - y|) = Real.exp (-x) * Real.exp (1 * y)
    have habs : |x - y| = x - y := by rw [abs_of_nonneg (by linarith)]
    rw [habs, show -(x - y) = -x + 1 * y by ring, Real.exp_add]
  rw [hsub, integral_const_mul, integral_exp_mul_Iic (a := 1) (by norm_num) (-R')]
  rw [show Real.exp (1 * -R') / 1 = Real.exp (-R') by rw [div_one]; ring_nf]
end Chemotaxis.Paper1
end
end

open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open Chemotaxis

theorem solution
    (p : CMParams) {u v : ℝ → ℝ} {M R R' s : ℝ}
    (hM : 0 ≤ M)
    (hu_nn : ∀ y, 0 ≤ u y) (hu_le : ∀ y, u y ≤ M)
    (hv_nn : ∀ y, 0 ≤ v y) (hv_le : ∀ y, v y ≤ M)
    (hs : ∀ y ∈ Set.Icc (-R') R', |u y - v y| ≤ s)
    (hR : 0 < R) (hRR' : R ≤ R') {x : ℝ} (hx : x ∈ Set.Icc (-R) R)
    (hu : IsCUnifBdd u) (hv : IsCUnifBdd v) :
    (∫ y, Real.exp (-|x - y|) * |(u y) ^ p.γ - (v y) ^ p.γ|) ≤
      2 * (rpowLip p.γ M * s) + 4 * (M ^ p.γ * (Real.exp R * Real.exp (-R'))) := by
  have hγ1 : (1 : ℝ) ≤ p.γ := by linarith [p.hγ]
  set L := rpowLip p.γ M with hL
  have hL0 : 0 ≤ L := rpowLip_nonneg hγ1 hM
  have hMγ0 : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM p.γ
  -- Lipschitz envelope for the power difference on the local ball, global Mγ bound elsewhere.
  have hLip := rpow_m_lipschitz_on_Icc (m := p.γ) (M := M) hγ1 hM
  -- pointwise: |(u y)^γ - (v y)^γ| ≤ L·s·𝟙[Icc] + 2 Mγ·(𝟙[Iic -R'] + 𝟙[Ici R'])  ... actually
  -- simpler: ≤ L·s + 2 Mγ·(indicator of complement of [-R',R']).
  -- We bound by  L*s  +  2 Mγ * (𝟙_{Iic (-R')} + 𝟙_{Ici R'}).
  have hMγ_bd : ∀ y, |(u y) ^ p.γ - (v y) ^ p.γ| ≤ 2 * M ^ p.γ := by
    intro y
    have hu' : (u y) ^ p.γ ≤ M ^ p.γ :=
      Real.rpow_le_rpow (hu_nn y) (hu_le y) (by linarith)
    have hv' : (v y) ^ p.γ ≤ M ^ p.γ :=
      Real.rpow_le_rpow (hv_nn y) (hv_le y) (by linarith)
    have hu0 : 0 ≤ (u y) ^ p.γ := Real.rpow_nonneg (hu_nn y) p.γ
    have hv0 : 0 ≤ (v y) ^ p.γ := Real.rpow_nonneg (hv_nn y) p.γ
    rw [abs_le]; constructor <;> nlinarith
  have hLip_bd : ∀ y ∈ Set.Icc (-R') R', |(u y) ^ p.γ - (v y) ^ p.γ| ≤ L * s := by
    intro y hy
    have hdist := hLip (Set.mem_Icc.mpr ⟨hu_nn y, hu_le y⟩)
      (Set.mem_Icc.mpr ⟨hv_nn y, hv_le y⟩)
    rw [edist_dist, edist_dist] at hdist
    -- LipschitzOnWith: dist (f a) (f b) ≤ K * dist a b
    have hd : dist ((u y) ^ p.γ) ((v y) ^ p.γ) ≤
        (Real.toNNReal L : ℝ) * dist (u y) (v y) := by
      have := hdist
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
      exact this
    rw [Real.coe_toNNReal _ hL0] at hd
    rw [Real.dist_eq, Real.dist_eq] at hd
    calc |(u y) ^ p.γ - (v y) ^ p.γ| ≤ L * |u y - v y| := hd
      _ ≤ L * s := mul_le_mul_of_nonneg_left (hs y hy) hL0
  -- Now the pointwise global envelope:
  -- |gγ y| ≤ L*s + 2Mγ * (indicator Iic(-R') + indicator Ici R')(y)
  have henvelope : ∀ y, |(u y) ^ p.γ - (v y) ^ p.γ| ≤
      L * s + 2 * M ^ p.γ *
        (Set.indicator (Iic (-R')) (fun _ => (1:ℝ)) y +
         Set.indicator (Ici R') (fun _ => (1:ℝ)) y) := by
    intro y
    have hR'pos : 0 < R' := lt_of_lt_of_le hR hRR'
    have hs0 : 0 ≤ s := le_trans (abs_nonneg _) (hs R' (by
      rw [Set.mem_Icc]; exact ⟨by linarith, le_refl R'⟩))
    have hLs0 : 0 ≤ L * s := mul_nonneg hL0 hs0
    have hind1nn : 0 ≤ Set.indicator (Iic (-R')) (fun _ => (1:ℝ)) y :=
      Set.indicator_nonneg (fun _ _ => by norm_num) y
    have hind2nn : 0 ≤ Set.indicator (Ici R') (fun _ => (1:ℝ)) y :=
      Set.indicator_nonneg (fun _ _ => by norm_num) y
    by_cases hyin : y ∈ Set.Icc (-R') R'
    · -- inside: Lipschitz bound, indicators only add nonneg slack
      have hlip := hLip_bd y hyin
      nlinarith [hlip, hind1nn, hind2nn, hMγ0]
    · -- outside: y < -R' or y > R'; one indicator is 1
      rw [Set.mem_Icc] at hyin; push Not at hyin
      by_cases hylo : y ≤ -R'
      · have hind1 : Set.indicator (Iic (-R')) (fun _ => (1:ℝ)) y = 1 :=
          Set.indicator_of_mem (by rw [Set.mem_Iic]; exact hylo) _
        nlinarith [hMγ_bd y, hind1, hind2nn, hMγ0, hLs0]
      · push Not at hylo
        have hyhi : R' ≤ y := le_of_lt (hyin (by linarith))
        have hind2 : Set.indicator (Ici R') (fun _ => (1:ℝ)) y = 1 :=
          Set.indicator_of_mem (by rw [Set.mem_Ici]; exact hyhi) _
        nlinarith [hMγ_bd y, hind2, hind1nn, hMγ0, hLs0]
  -- Integrate the envelope.
  set ind1 : ℝ → ℝ := Set.indicator (Iic (-R')) (fun _ => (1:ℝ)) with hind1def
  set ind2 : ℝ → ℝ := Set.indicator (Ici R') (fun _ => (1:ℝ)) with hind2def
  -- LHS integrand
  have henv_int :
      Integrable (fun y => Real.exp (-|x - y|) * |(u y) ^ p.γ - (v y) ^ p.γ|) := by
    have hgu : IsCUnifBdd (fun y => (u y) ^ p.γ) := rpow_cunif_bdd_of_nonneg p hu hu_nn
    have hgv : IsCUnifBdd (fun y => (v y) ^ p.γ) := rpow_cunif_bdd_of_nonneg p hv hv_nn
    have habs_cunif : IsCUnifBdd (fun y => |(u y) ^ p.γ - (v y) ^ p.γ|) := by
      refine ⟨(hgu.1.sub hgv.1).abs, ?_⟩
      rcases hgu.2 with ⟨Mu, hMu⟩; rcases hgv.2 with ⟨Mv, hMv⟩
      exact ⟨Mu + Mv, fun y => by
        rw [abs_abs]; exact le_trans (abs_sub _ _) (add_le_add (hMu y) (hMv y))⟩
    rcases habs_cunif.2 with ⟨B, hB⟩
    have hdom : Integrable (fun y => Real.exp (-(1:ℝ) * |x - y|) * B) := by
      have hBconst : IsCUnifBdd (fun _ : ℝ => B) := ⟨continuous_const, ⟨|B|, fun _ => le_refl |B|⟩⟩
      simpa [Real.sqrt_one] using
        Psi_kernel_integrable_of_isCUnifBdd (u := fun _ : ℝ => B) (l := 1) one_pos hBconst x
    refine Integrable.mono' hdom
      (((by fun_prop : Continuous fun y : ℝ => Real.exp (-|x - y|)).aestronglyMeasurable).mul
        habs_cunif.1.aestronglyMeasurable) (Filter.Eventually.of_forall (fun y => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hee : Real.exp (-|x - y|) = Real.exp (-(1:ℝ) * |x - y|) := by congr 1; ring
    rw [hee]
    exact mul_le_mul_of_nonneg_left (by have := hB y; rwa [abs_abs] at this) (Real.exp_nonneg _)
  -- RHS integrand pieces
  have hexp_int := exp_neg_abs_sub_integrable x
  have hkernel_nn : ∀ y, 0 ≤ Real.exp (-|x - y|) := fun y => (Real.exp_nonneg _)
  -- ∫ exp * ind_s = ∫_{s} exp
  have hsplit_ind1 :
      ∫ y, Real.exp (-|x - y|) * ind1 y = ∫ y in Iic (-R'), Real.exp (-|x - y|) := by
    rw [hind1def]
    rw [show (fun y => Real.exp (-|x - y|) * Set.indicator (Iic (-R')) (fun _ => (1:ℝ)) y)
          = Set.indicator (Iic (-R')) (fun y => Real.exp (-|x - y|)) from ?_]
    · rw [MeasureTheory.integral_indicator measurableSet_Iic]
    · funext y; by_cases hy : y ∈ Iic (-R')
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; ring
  have hsplit_ind2 :
      ∫ y, Real.exp (-|x - y|) * ind2 y = ∫ y in Ici R', Real.exp (-|x - y|) := by
    rw [hind2def]
    rw [show (fun y => Real.exp (-|x - y|) * Set.indicator (Ici R') (fun _ => (1:ℝ)) y)
          = Set.indicator (Ici R') (fun y => Real.exp (-|x - y|)) from ?_]
    · rw [MeasureTheory.integral_indicator measurableSet_Ici]
    · funext y; by_cases hy : y ∈ Ici R'
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; ring
  -- envelope integrability for the RHS
  have hind1_int : Integrable (fun y => Real.exp (-|x - y|) * ind1 y) := by
    rw [hind1def]
    have : (fun y => Real.exp (-|x - y|) * Set.indicator (Iic (-R')) (fun _ => (1:ℝ)) y)
         = Set.indicator (Iic (-R')) (fun y => Real.exp (-|x - y|)) := by
      funext y; by_cases hy : y ∈ Iic (-R')
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; ring
    rw [this]
    exact hexp_int.indicator measurableSet_Iic
  have hind2_int : Integrable (fun y => Real.exp (-|x - y|) * ind2 y) := by
    rw [hind2def]
    have : (fun y => Real.exp (-|x - y|) * Set.indicator (Ici R') (fun _ => (1:ℝ)) y)
         = Set.indicator (Ici R') (fun y => Real.exp (-|x - y|)) := by
      funext y; by_cases hy : y ∈ Ici R'
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; ring
    rw [this]
    exact hexp_int.indicator measurableSet_Ici
  set f0 : ℝ → ℝ := fun y => (L * s) * Real.exp (-|x - y|) with hf0
  set f1 : ℝ → ℝ := fun y => (2 * M ^ p.γ) * (Real.exp (-|x - y|) * ind1 y) with hf1
  set f2 : ℝ → ℝ := fun y => (2 * M ^ p.γ) * (Real.exp (-|x - y|) * ind2 y) with hf2
  have hf0_int : Integrable f0 := hexp_int.const_mul (L*s)
  have hf1_int : Integrable f1 := hind1_int.const_mul (2*M^p.γ)
  have hf2_int : Integrable f2 := hind2_int.const_mul (2*M^p.γ)
  have heq_rhs : (fun y => Real.exp (-|x - y|) * (L * s + 2 * M ^ p.γ * (ind1 y + ind2 y)))
      = (fun y => f0 y + f1 y + f2 y) := by
    funext y; simp only [hf0, hf1, hf2]; ring
  have hrhs_int :
      Integrable (fun y => Real.exp (-|x - y|) *
        (L * s + 2 * M ^ p.γ * (ind1 y + ind2 y))) := by
    rw [heq_rhs]; exact (hf0_int.add hf1_int).add hf2_int
  -- main chain
  have hmono :
      (∫ y, Real.exp (-|x - y|) * |(u y) ^ p.γ - (v y) ^ p.γ|) ≤
        ∫ y, Real.exp (-|x - y|) * (L * s + 2 * M ^ p.γ * (ind1 y + ind2 y)) := by
    apply integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun y => mul_nonneg (hkernel_nn y) (abs_nonneg _)))
      hrhs_int
    refine Filter.Eventually.of_forall (fun y => ?_)
    exact mul_le_mul_of_nonneg_left (henvelope y) (hkernel_nn y)
  refine le_trans hmono ?_
  -- evaluate RHS
  have hRHS_eq :
      (∫ y, Real.exp (-|x - y|) * (L * s + 2 * M ^ p.γ * (ind1 y + ind2 y)))
      = (L * s) * (∫ y, Real.exp (-|x - y|))
        + 2 * M ^ p.γ * (∫ y, Real.exp (-|x - y|) * ind1 y)
        + 2 * M ^ p.γ * (∫ y, Real.exp (-|x - y|) * ind2 y) := by
    rw [heq_rhs]
    rw [integral_add (f := fun y => f0 y + f1 y) (g := f2) (hf0_int.add hf1_int) hf2_int]
    rw [integral_add (f := f0) (g := f1) hf0_int hf1_int]
    simp only [hf0, hf1, hf2, integral_const_mul]
  rw [hRHS_eq, exp_neg_abs_sub_integral_eq, hsplit_ind1, hsplit_ind2]
  -- tail bounds
  have hxleR' : x ≤ R' := le_trans hx.2 hRR'
  have hnegR'le : -R' ≤ x := le_trans (by linarith [hRR'] : -R' ≤ -R) hx.1
  have htail1 := exp_neg_abs_sub_Iic_le hnegR'le
  have htail2 := exp_neg_abs_sub_Ici_le hxleR'
  have hMγ0' : 0 ≤ 2 * M ^ p.γ := by positivity
  have hexR : Real.exp (-x) ≤ Real.exp R := Real.exp_le_exp.mpr (by linarith [hx.1])
  have hexR2 : Real.exp x ≤ Real.exp R := Real.exp_le_exp.mpr (by linarith [hx.2])
  have heR0 : 0 ≤ Real.exp (-R') := Real.exp_nonneg _
  -- ∫_{Iic(-R')} exp ≤ e^{-x} e^{-R'} ≤ e^R e^{-R'}
  have ht1 : (∫ y in Iic (-R'), Real.exp (-|x - y|)) ≤ Real.exp R * Real.exp (-R') :=
    le_trans htail1 (mul_le_mul_of_nonneg_right hexR heR0)
  have ht2 : (∫ y in Ici R', Real.exp (-|x - y|)) ≤ Real.exp R * Real.exp (-R') :=
    le_trans htail2 (mul_le_mul_of_nonneg_right hexR2 heR0)
  nlinarith [mul_le_mul_of_nonneg_left ht1 hMγ0', mul_le_mul_of_nonneg_left ht2 hMγ0']
