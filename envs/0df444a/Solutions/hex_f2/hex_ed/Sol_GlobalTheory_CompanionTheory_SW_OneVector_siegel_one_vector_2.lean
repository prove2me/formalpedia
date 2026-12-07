-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SW.OneVector.siegel_one_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:39:37.437791+00:00
-- url     : https://prove2.me/submissions/a1347e9a-c6e4-4f41-81ae-e69381cd2f2c

import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_fa.hex_7a.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_SwOne
import Definitions.hex_68.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureRankOne
import Theorems.hex_9f.hex_6f.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_sw_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.OneVector
namespace GlobalTheory.CompanionTheory.SW.OneVector
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → 3 ≤ M → ∀ (T : Matrix (Fin 1) (Fin 1) E) (hT : ∀ a b, σ (T b a) = T a b), T.det ≠ 0 → SWMeas σ J T hT :=
  CompanionTheory.PlacePermOperatorBicommutantSpan.sw_one
end GlobalTheory.CompanionTheory.SW.OneVector
