-- Prove2me | solution 1 for Annulus.equalWidth_overlap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:32:04.409135+00:00
-- url     : https://prove2.me/submissions/4ef2e8f5-8b35-4c81-a154-72efa314e77c

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Theorems.hex_ff.hex_f5.Thm_Annulus_exists_finalPruning
public import Theorems.hex_0a.hex_5d.Thm_Annulus_volume_finalHole_le
public import Theorems.hex_99.hex_60.Thm_Annulus_sum_volume_dense_le
public import Theorems.hex_13.hex_dd.Thm_Annulus_cEq_pos
public import Theorems.hex_22.hex_ce.Thm_Annulus_kRho_pos
public import Theorems.hex_93.hex_ea.Thm_Annulus_pruning_hole
public import Theorems.hex_a2.hex_2e.Thm_Annulus_removable_pays
public import Theorems.hex_61.hex_72.Thm_Annulus_volume_denseRegion_le


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) {w r : ℝ} (hw0 : 0 < w) (hw : EqualWidth P w)
    (hr : 0 < r) (hrρ : r ≤ kRho / 2000) (hwr : w ≤ r / 100) (hsep : AngleSep P w)
    (hH : holeF P ⊆ closedBall 0 r) :
    ENNReal.ofReal (cEq / r) * volume (holeF P) ≤ excessF P := by
  classical
  obtain ⟨pairs, hfin⟩ := exists_finalPruning P
  set m := pairs.card
  set U := denseRegion P kDelta
  have hprune := pruning_hole P hw0 hw hr hrρ hwr hsep hH hfin
  have hcount := volume_finalHole_le P hw0.le hw pairs
  have hρ0 : 0 < kRho := kRho_pos
  have hγ0 : 0 < kGamma := by norm_num [kGamma]
  have hδ : (0 : ℝ) < kDelta := by norm_num [kDelta]
  have hwρ : w ≤ kRho / 100 := by
    have : r / 100 ≤ kRho / 100 := by
      have : r ≤ kRho := by have := kRho_pos; linarith
      linarith
    linarith
  have hpay : ∀ p ∈ pairs, ENNReal.ofReal (kGamma * kRho * w) ≤
      volume (U ∩ ((P p.1).carrier ∪ (P p.2).carrier) ∩ closedBall 0 (5 * kRho)) := by
    intro p hp
    have hrem := hfin.removable p hp
    exact removable_pays P hw0 hwρ hw hrem (hsep _ _ hrem.1.2.2.2.1)
  have hsum := sum_volume_dense_le P hfin.toIsPruning kDelta
  have hvit := volume_denseRegion_le P kDelta
  -- the pay bound summed
  have hm : ENNReal.ofReal (m * (kGamma * kRho * w)) ≤ volume U + excessF P := by
    refine le_trans ?_ hsum
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_le_sum hpay
  by_cases hI : excessF P = ∞
  · rw [hI]; exact le_top
  -- finiteness
  have hV0 : volume (holeF P) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : Plane)) (r := r)).ne
      (measure_mono hH)
  have hU : volume U ≠ ∞ := by
    intro hU
    rw [hU, ENNReal.mul_top (by simpa using hδ)] at hvit
    exact hI (by
      rcases eq_top_or_lt_top (excessF P) with h | h
      · exact h
      · exfalso; exact absurd hvit (not_le.2 (ENNReal.mul_lt_top (by simp) h)))
  have hVf : volume (finalHole P pairs) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hV0, ENNReal.ofReal_ne_top⟩) hcount
  -- pass to real numbers
  set v0 := (volume (holeF P)).toReal
  set vf := (volume (finalHole P pairs)).toReal
  set I := (excessF P).toReal
  set u := (volume U).toReal
  have hv0 : 0 ≤ v0 := ENNReal.toReal_nonneg
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  have e1 : kRho / (1000 * r) * v0 ≤ vf := by
    have := ENNReal.toReal_mono hVf hprune
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have e2 : vf ≤ v0 + 4 * w * m := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hV0, ENNReal.ofReal_ne_top⟩) hcount
    rwa [ENNReal.toReal_add hV0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at this
  have e3 : m * (kGamma * kRho * w) ≤ u + I := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hU, hI⟩) hm
    rwa [ENNReal.toReal_add hU hI, ENNReal.toReal_ofReal (by positivity)] at this
  have e4 : kDelta * u ≤ 25 * I := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hI) hvit
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] at this
  -- conclude
  rw [← ENNReal.ofReal_toReal hI, ← ENNReal.ofReal_toReal hV0, ← ENNReal.ofReal_mul
    (by have := cEq_pos; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hlam : 2 ≤ kRho / (1000 * r) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h5 : kRho / (1000 * r) * v0 ≤ 8 * (w * m) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hlam) hv0]
  have h7 : kRho * v0 ≤ 8000 * r * (w * m) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h5
    linarith
  have h8 : kGamma * kRho * (w * m) ≤ (25 / kDelta + 1) * I := by
    have hu : u ≤ 25 / kDelta * I := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
    nlinarith
  have key : kGamma * kRho ^ 2 * v0 ≤ I * (8000 * (25 / kDelta + 1) * r) := by
    calc kGamma * kRho ^ 2 * v0 = kGamma * kRho * (kRho * v0) := by ring
      _ ≤ kGamma * kRho * (8000 * r * (w * m)) := by gcongr
      _ = 8000 * r * (kGamma * kRho * (w * m)) := by ring
      _ ≤ 8000 * r * ((25 / kDelta + 1) * I) := by gcongr
      _ = _ := by ring
  unfold cEq
  rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith
end Annulus
