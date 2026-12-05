-- Prove2me | solution 1 for GlobalTheory.KapVal.norm_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:03:41.943468+00:00
-- url     : https://prove2.me/submissions/4d62f763-7be7-4afb-aa12-c50f8dc0f08f

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_cc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelativeDeterminantIsometryNormOneStatement
import Definitions.hex_06.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticAtMostTwoPrimesOverStatement
import Definitions.hex_4e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugateEmbeddingsInduceDifferentPrimesSplitStatement
import Definitions.hex_67.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationOfGeneratorOfPowStatement
import Definitions.hex_48.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ComplexPadicNormKappaSplitPrimeStatement
import Definitions.hex_f3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormKappaSqMulDetIsometryEqOne
import Theorems.hex_eb.hex_98.Thm_GlobalTheory_KapVal_norm_eq_one_of_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open GlobalTheory GlobalTheory.KapVal
open IsDedekindDomain
variable {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [NumberField K]
theorem solution (j : K →+* ℂ_[q]) (w : HeightOneSpectrum (𝓞 K))
    (hw : ∀ y : 𝓞 K, y ∈ w.asIdeal ↔ ‖j (y : K)‖ < 1) (n : ℕ) (π : 𝓞 K)
    (hπ : w.valuation K (π : K) = WithZero.exp (-(n : ℤ))) (x : K) (hx : x ≠ 0) :
    ‖j x‖ ^ n = ‖j (π : K)‖ ^ (-WithZero.log (w.valuation K x)) := by
  set y := -WithZero.log (w.valuation K x) with hy
  have hv0 : w.valuation K x ≠ 0 := by simpa using hx
  have hvx : w.valuation K x = WithZero.exp (-y) := by
    rw [hy, neg_neg, WithZero.exp_log hv0]
  have hπ0 : (π : K) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hz : w.valuation K (x ^ n * (π : K) ^ (-y)) = 1 := by
    rw [map_mul, map_pow, map_zpow₀, hvx, hπ, ← WithZero.exp_nsmul, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    rw [← WithZero.exp_zero]
    congr 1
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  have h1 := norm_eq_one_of_val j w hw _ hz
  rw [map_mul, map_pow, map_zpow₀, norm_mul, norm_pow, norm_zpow] at h1
  have hjπ : ‖j (π : K)‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact (map_ne_zero j).2 hπ0
  have h2 : ‖j (π : K)‖ ^ (-y) * ‖j (π : K)‖ ^ y = 1 := by
    rw [← zpow_add₀ hjπ, neg_add_cancel, zpow_zero]
  calc ‖j x‖ ^ n = ‖j x‖ ^ n * (‖j (π : K)‖ ^ (-y) * ‖j (π : K)‖ ^ y) := by rw [h2, mul_one]
    _ = (‖j x‖ ^ n * ‖j (π : K)‖ ^ (-y)) * ‖j (π : K)‖ ^ y := by ring
    _ = ‖j (π : K)‖ ^ y := by rw [h1, one_mul]
