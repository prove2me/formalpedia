-- Prove2me | solution 1 for GlobalTheory.LineBound.ht_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:02:31.053449+00:00
-- url     : https://prove2.me/submissions/3d6fcd91-cd8f-4682-896d-6efe54487c93

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GradedPieceSizesUnipotentLeviCompactMove
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5d.hex_6d.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_SpanMuMin
import Definitions.hex_db.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeastSizePowMulSqrtAbsNormLeProdNorms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Formalism.MainNotions.S GlobalTheory.Count Formalism.REAL Formalism.HN
noncomputable section
open GlobalTheory GlobalTheory.LineBound
namespace GlobalTheory.LineBound
theorem _root_.solution {K V ι : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V)
    (X : InfinitePlace K → Matrix ι ι ℂ) (L : Submodule (𝓞 K) V) : 0 ≤ ht b X L := by
  unfold ht
  have hc : 0 ≤ Formalism.F.covol (zl (Formalism.HermitianLatticesTheory.realize b X) L) := by
    unfold Formalism.F.covol
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)) hc
end GlobalTheory.LineBound
