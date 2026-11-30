-- Prove2me | solution 1 for GlobalTheory.ProdThetaConj.ConjPair.const_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:41:06.564491+00:00
-- url     : https://prove2.me/submissions/3f84279b-3a6c-4dd4-9b5b-5e6726775b23

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_a3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialDerivCauchyBoundGaussianGrowth
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineDerivListCompForm
import Theorems.hex_32.hex_ef.Thm_GlobalTheory_ProdThetaConj_ConjPair_taylor_eq
import Theorems.hex_11.hex_2e.Thm_GlobalTheory_ProdThetaConj_taylor_const_mul
import Theorems.hex_25.hex_2e.Thm_GlobalTheory_ConjSeries_taylor_eq_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.ProdThetaConj
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped BigOperators
variable {D : D7} {N N' : ℕ} {s : ℂ →+* ℂ}
namespace GlobalTheory.ProdThetaConj
namespace ConjPair
theorem _root_.solution {F F' : VC D N N' → ℂ} (h : ConjPair D s F F') (a : ℂ) :
    ConjPair D s (fun z => a * F z) (fun z => s a * F' z) := by
  refine ⟨h.1.const_mul a, h.2.1.const_mul _, ?_⟩
  ext α
  rw [MvPowerSeries.coeff_map, ← ConjSeries.taylor_eq_coeff, ← ConjSeries.taylor_eq_coeff,
    taylor_const_mul h.1, taylor_const_mul h.2.1, map_mul, h.taylor_eq]
end ConjPair
end GlobalTheory.ProdThetaConj
