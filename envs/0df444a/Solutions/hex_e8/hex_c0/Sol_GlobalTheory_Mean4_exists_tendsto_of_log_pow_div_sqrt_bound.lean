-- Prove2me | solution 1 for GlobalTheory.Mean4.exists_tendsto_of_log_pow_div_sqrt_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:40:42.893698+00:00
-- url     : https://prove2.me/submissions/1f279cb0-9a6b-4fac-ab20-f0b508fcb0ed

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_60.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormOfFunctional
import Definitions.hex_f6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormPowEqSumMonomial
import Definitions.hex_9c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfEvalEqZeroOnOpen
import Definitions.hex_42.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyExistsOfCauchy
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mean4
namespace GlobalTheory.Mean4
theorem _root_.solution (F : ℝ → ℝ) (C R₀ : ℝ) (d : ℕ)
    (h : ∀ R R' : ℝ, R₀ ≤ R → R ≤ R' → |F R - F R'| ≤ C * Real.log R ^ d / Real.sqrt R) :
    ∃ L, Tendsto F atTop (𝓝 L) := by
  have h0 : Tendsto (fun R : ℝ => C * Real.log R ^ d / Real.sqrt R) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (d : ℝ) (s := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
    have h2 := h1.const_mul C
    rw [mul_zero] at h2
    refine h2.congr fun R => ?_
    rw [Real.sqrt_eq_rpow, Real.rpow_natCast, mul_div_assoc]
  have hc : CauchySeq F := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨R, hR1, hR2⟩ := ((h0.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop R₀)).exists
    refine ⟨R, fun R' hR' => ?_⟩
    rw [dist_comm, Real.dist_eq]
    exact (h R R' hR2 hR').trans_lt hR1
  exact cauchySeq_tendsto_of_complete hc
end GlobalTheory.Mean4
