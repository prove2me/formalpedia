-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.nIntAt_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:05:22.580723+00:00
-- url     : https://prove2.me/submissions/ead00243-2a9e-4c32-9851-ea9c57dd56c3

import Definitions.hex_aa.hex_50.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_E0EqSingleNhFst
import Definitions.hex_75.hex_95.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_NHeisInt
import Definitions.hex_51.hex_5d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_NIntStep
import Theorems.hex_d7.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_dimN_succ
import Theorems.hex_c6.hex_f4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_ns_meas_F
import Theorems.hex_b0.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_ns_cont_mulM
import Theorems.hex_4c.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_ns_cont_levM
import Theorems.hex_26.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_ns_meas_heis0
import Theorems.hex_3e.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_ns_meas_G
import Theorems.hex_48.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_ns_sigmaFinite
import Theorems.hex_51.hex_df.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_ns_point
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_67.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_heis_lint_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
theorem _root_.solution (hNR : NRecHaar) (hHU : HaarUnique) (hCN : ClosedN) (hHN : HaarNExists) (hGL : GNLower)
    (k r' : ℕ) (ih : NIntAt k r') : NIntAt k (1 + r') := by
  intro μN hμN b hb
  obtain ⟨μ', hμ'⟩ := hHN k r'
  have hν := hNR k r' μ' hμ'
  obtain ⟨c, hc⟩ := hHU k (1 + r') (Nset k (1 + r')) _ μN (hCN k (1 + r')) hν hμN.conc hμN.left
    hμN.finite_compact
  have hσ : SigmaFinite μ' := ns_sigmaFinite hμ'
  have hdim := dimN_succ k r'
  set m : ℝ := ((2 * r' + k + 1 : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set d : ℝ := ((2 * m + 1) + (b - dimN k r')) / 2 with hd
  have hd1 : 2 * m + 1 < d := by rw [hd]; linarith
  have hd2 : (dimN k r' : ℝ) < b - d := by rw [hd]; linarith
  have hd0 : 0 ≤ d := by linarith
  have hdb : d ≤ b := by
    have : (0 : ℝ) ≤ dimN k r' := Nat.cast_nonneg _
    linarith
  have hae : ∀ᵐ z ∂((volume : Measure (HPar k r')).prod μ'), (Matrix.of z.2 : Mat k r') ∈ Nset k r' := by
    have h0 : ∀ᵐ y ∂μ', (Matrix.of y : Mat k r') ∈ Nset k r' := by rw [ae_iff]; exact hμ'.conc
    exact Measure.quasiMeasurePreserving_snd.ae h0
  have hfin : ∫⁻ x : Mt k (1 + r'), ENNReal.ofReal (gN (Matrix.of x : Mat k (1 + r')) ^ (-b))
      ∂(((μHeis k r').prod (μ'.map (levM k r'))).map mulM) < ∞ := by
    rw [lintegral_map (ns_meas_F b) ns_cont_mulM.measurable, μHeis,
      Measure.map_prod_map (volume : Measure (HPar k r')) μ' (ns_meas_heis0 k r') (ns_cont_levM k r').measurable,
      lintegral_map (f := fun a : Mt k (1 + r') × Mt k (1 + r') => ENNReal.ofReal (gN (Matrix.of (mulM a) : Mat k (1 + r')) ^ (-b)))
        ((ns_meas_F b).comp ns_cont_mulM.measurable)
        ((ns_meas_heis0 k r').prodMap (ns_cont_levM k r').measurable)]
    calc _ ≤ ∫⁻ z : HPar k r' × Mt k r',
          ENNReal.ofReal ((1 + ∑ i, Complex.normSq (z.1.1 i) + z.1.2 ^ 2) ^ (-(d / 2))) *
            ENNReal.ofReal (gN (Matrix.of z.2 : Mat k r') ^ (-(b - d))) ∂((volume : Measure (HPar k r')).prod μ') := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with z hz
          exact ns_point hGL k r' hd0 hdb z.1 z.2 hz
      _ = (∫⁻ x : HPar k r', ENNReal.ofReal ((1 + ∑ i, Complex.normSq (x.1 i) + x.2 ^ 2) ^ (-(d / 2)))) *
            ∫⁻ y, ENNReal.ofReal (gN (Matrix.of y : Mat k r') ^ (-(b - d))) ∂μ' :=
          lintegral_prod_mul (ns_meas_G k r' d).aemeasurable (ns_meas_F (b - d)).aemeasurable
      _ < ∞ := ENNReal.mul_lt_top (heis_lint_fin (2 * r' + k + 1) (by rw [hm] at hd1; exact_mod_cast hd1))
          (ih μ' hμ' (b - d) hd2)
  rw [hc, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hfin
end ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
