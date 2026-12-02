-- Prove2me | Theorems.hex_35.hex_1e.Thm_GlobalTheory_GaugeEx_SwapLoc_hR_incl
-- name    : GlobalTheory.GaugeEx.SwapLoc.hR_incl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:33:11.656163+00:00
-- url     : https://prove2.me/theorems/351e9d54-84bd-57f7-9da4-c1a0355b09f3
-- title:
--   Swap Loc: h R incl
-- statement:
--   The Swap Loc construction uses the h R incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoStepMeasureOrthogonalBasisSwapLocal.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoStepMeasureOrthogonalBasisSwapLocal.lean#L111-L113

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_c6.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapPairsContinuousDensityNearDiagonalStatement
import Definitions.hex_a1.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreFamilyHermitianQuadraticFormAtUnitPropsStatement
import Definitions.hex_88.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasureInvariantSupportedOrbitNeZeroStatement
import Definitions.hex_af.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemenStatement
import Definitions.hex_e0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarMeasureGramGL2ActionTensorStatement
import Definitions.hex_49.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VectorTupleProductMeasureTwoSidedActionStatement
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorNiceRingArtinianReducedOpenUnits
import Definitions.hex_f2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepPairMeasureFiniteOnCompactsStatement
import Definitions.hex_c5.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepMeasureOrthogonalBasisSwapLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.SwapLoc
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E)

theorem GlobalTheory.GaugeEx.SwapLoc.hR_incl {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (x y : Fin M → E) :
    hR R σ J (fun i => inclR R (x i)) (fun i => inclR R (y i)) = inclR R (hE σ J x y) := by sorry
