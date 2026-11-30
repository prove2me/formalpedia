-- Prove2me | solution 1 for GlobalTheory.FlagBase.LeviInt.measurable_detNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:43:51.283136+00:00
-- url     : https://prove2.me/submissions/e2b51fd2-4949-4ada-a241-6fcfcb789acf

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_cb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralRpowNegChangeOfVariable
import Definitions.hex_6f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSqStatement
import Definitions.hex_19.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLeviRealPlacesProductMeasureStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_75.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorIntegralModIntegralPointsLe
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.LeviInt
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.FlagBase.LeviInt
theorem _root_.solution : Measurable (detNorm E j) := by
  have hc : Continuous fun x : InfinitePlace E → Fin j → Fin j → ℂ =>
      ∏ w, ‖(Matrix.of (x w)).det‖ ^ 2 := by
    refine continuous_finsetProd _ fun w _ => ?_
    exact ((Continuous.matrix_det (continuous_apply w :
      Continuous fun x : InfinitePlace E → Fin j → Fin j → ℂ => Matrix.of (x w))).norm).pow 2
  exact hc.measurable
end GlobalTheory.FlagBase.LeviInt
