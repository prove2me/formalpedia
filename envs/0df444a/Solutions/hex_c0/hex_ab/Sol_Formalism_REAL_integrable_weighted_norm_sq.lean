-- Prove2me | solution 1 for Formalism.REAL.integrable_weighted_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T14:38:43.676119+00:00
-- url     : https://prove2.me/submissions/4a9b4840-2863-4309-af8c-cab61decaf21

import Definitions.hex_d9.hex_19.Def_Formalism_RealPlaceAnalysis_SmoothVectorGrowthBound
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_c1.hex_94.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexificationHolds
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_d7.hex_69.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CasComm
import Definitions.hex_6e.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SmoothOnGroupSum
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Theorems.hex_9b.hex_5d.Thm_Formalism_REAL_integrable_of_ofReal
import Theorems.hex_29.hex_dd.Thm_Formalism_REAL_weight_mul_conj_eq
import Theorems.hex_00.hex_87.Thm_Formalism_REAL_integrable_weight_product

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ENNReal
set_option linter.unusedSimpArgs false
noncomputable section
open Formalism Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool}
namespace Formalism.REAL
theorem _root_.solution (hl : HhLip) (a : ℝ) {R : ℝ} (hR : 0 < R) {v : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hv : SmoothOnG ε v) :
    Integrable (fun g : UJ ε => weightProfileAlt a R (hh (toM g)) * ‖v (toM g)‖ ^ 2) (muG ε) := by
  apply integrable_of_ofReal
  refine (integrable_weight_product hl a hR hv hv).congr (Eventually.of_forall fun g => ?_)
  exact weight_mul_conj_eq a R _ _
end Formalism.REAL
