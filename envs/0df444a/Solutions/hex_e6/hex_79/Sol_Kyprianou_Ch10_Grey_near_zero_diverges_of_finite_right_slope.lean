-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.near_zero_diverges_of_finite_right_slope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T08:57:05.624329+00:00
-- url     : https://prove2.me/submissions/b82d5a86-4af3-4545-9b4c-d584c7582172

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

private theorem inverse_lintegral_Ioo_top {b : ℝ} (hb : 0 < b) :
    (∫⁻ s in Ioo (0 : ℝ) b, ENNReal.ofReal (s⁻¹)) = ⊤ := by
  by_contra hn
  have hm : Measurable (fun s : ℝ => s⁻¹) := measurable_inv
  have hp : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) b)] (fun s : ℝ => s⁻¹) :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun s hs => inv_nonneg.mpr hs.1.le)
  have hi : IntegrableOn (fun s : ℝ => s⁻¹) (Ioo (0 : ℝ) b) :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hp).mp hn
  have hh : IntegrableOn (fun s : ℝ => s ^ (-1 : ℝ)) (Ioo (0 : ℝ) b) := by
    simpa only [Real.rpow_neg_one] using hi
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hb).mp hh)

/-- Finite right slope and absence of killing bound the mechanism in absolute
value by a linear function near zero. Its reciprocal therefore has divergent
mass on every right neighbourhood, with mechanism zeros treated as infinity. -/
theorem solution
    (T : Mechanism.Parameters) (r : ℝ) (hkill : T.killing = 0)
    (hr : HasRightSlope (Mechanism.psi T) (r : EReal)) :
    GreyNearZeroDivergence T := by
  have hzero : Mechanism.psi T 0 = 0 := by
    simp [Mechanism.psi, Mechanism.jumpIntegrand, hkill]
  have hs : Tendsto (fun t : Time => Mechanism.psi T t / (t : ℝ))
      (nhdsWithin (0 : Time) (Ioi 0)) (𝓝 r) := by
    apply EReal.tendsto_coe.mp
    simpa only [HasRightSlope, hzero, EReal.coe_div, EReal.coe_zero, sub_zero] using hr
  let C : ℝ := |r| + 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (by dsimp [C]; linarith [abs_nonneg r])
  have hEv : ∀ᶠ t in nhdsWithin (0 : Time) (Ioi 0),
      |Mechanism.psi T t / (t : ℝ)| < C :=
    ((continuous_abs.continuousAt.tendsto).comp hs).eventually_lt_const
      (by dsimp [C]; linarith)
  obtain ⟨e, he, hBound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEv
  intro δ hδ
  let b : Time := min e δ
  have hb : 0 < b := lt_min he hδ
  have hbc : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  let k : Mass := ENNReal.ofReal C⁻¹
  have hk : k ≠ 0 := by
    dsimp [k]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hC))
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal (s⁻¹)) :=
    measurable_inv.ennreal_ofReal
  have hLower :
      (∫⁻ s in Ioo (0 : ℝ) (b : ℝ), k * ENNReal.ofReal (s⁻¹)) = ⊤ := by
    rw [lintegral_const_mul k hm, inverse_lintegral_Ioo_top hbc, ENNReal.mul_top hk]
  apply top_unique
  rw [← hLower]
  calc
    _ ≤ ∫⁻ s in Ioo (0 : ℝ) (b : ℝ), reciprocalAbsMechanism T (Real.toNNReal s) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : (Real.toNNReal s : ℝ) = s := Real.coe_toNNReal _ hs.1.le
      have ht : Real.toNNReal s ∈ Ioo (0 : Time) e := by
        constructor
        · exact Real.toNNReal_pos.mpr hs.1
        · change (Real.toNNReal s : ℝ) < (e : ℝ)
          rw [hts]
          exact hs.2.trans_le (by exact_mod_cast min_le_left e δ)
      have hp : |Mechanism.psi T (Real.toNNReal s)| ≤ C * s := by
        have hh := hBound ht
        change |Mechanism.psi T (Real.toNNReal s) / (Real.toNNReal s : ℝ)| < C at hh
        rw [hts, abs_div, abs_of_pos hs.1] at hh
        exact (div_lt_iff₀ hs.1).mp hh |>.le
      by_cases hz : Mechanism.psi T (Real.toNNReal s) = 0
      · simp [reciprocalAbsMechanism, hz]
      · rw [reciprocalAbsMechanism, if_neg hz]
        rw [show k * ENNReal.ofReal s⁻¹ = ENNReal.ofReal (1 / (C * s)) by
          rw [show 1 / (C * s) = C⁻¹ * s⁻¹ by simp [div_eq_mul_inv, mul_inv_rev, mul_comm]]
          exact (ENNReal.ofReal_mul (inv_nonneg.mpr hC.le)).symm]
        exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (abs_pos.mpr hz) hp)
    _ ≤ _ := by
      apply lintegral_mono_set
      intro s hs
      exact ⟨hs.1, hs.2.le.trans (by exact_mod_cast min_le_right e δ)⟩
