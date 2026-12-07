-- Prove2me | Theorems.hex_24.hex_1d.Thm_PositivityTheory_SiegelWeilFormula_HeightDict_vol_image_mulVec
-- name    : PositivityTheory.SiegelWeilFormula.HeightDict.vol_image_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:12:35.21506+00:00
-- url     : https://prove2.me/theorems/241d7f76-596f-58fc-a4a6-568ac0dec33a
-- title:
--   Height Dict: vol image mul Vec
-- statement:
--   The Height Dict construction uses the vol image mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/HeightLattices/VolImageMulVec.lean#L35-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/HeightLattices/VolImageMulVec.lean#L35-L92

import Definitions.hex_41.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrablePowerNormCompact
import Definitions.hex_40.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharMulVecArtinianReduced
import Definitions.hex_61.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfSS
import Definitions.hex_91.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenOf
import Definitions.hex_eb.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_VolImageMulVec
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.HeightDict
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.HeightDict.vol_image_mulVec (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (μ : Measure (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E))
    [μ.IsAddHaarMeasure] (M : GL (Fin n) (HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)) (L : Set (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)) :
    μ ((fun y => M.1 *ᵥ y) '' L) =
      ((GlobalTheory.Doubling.absEv F E v (Matrix.GeneralLinearGroup.det M) : ℝ≥0) : ℝ≥0∞) * μ L := by sorry
