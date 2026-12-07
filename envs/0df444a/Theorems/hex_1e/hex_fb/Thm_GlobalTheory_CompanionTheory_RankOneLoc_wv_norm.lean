-- Prove2me | Theorems.hex_1e.hex_fb.Thm_GlobalTheory_CompanionTheory_RankOneLoc_wv_norm
-- name    : GlobalTheory.CompanionTheory.RankOneLoc.wv_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:58:28.190233+00:00
-- url     : https://prove2.me/theorems/1efb9cf2-96a9-53d8-8145-89e835061208
-- title:
--   Rank One Loc: wv norm
-- statement:
--   The Rank One Loc construction uses the wv norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityOfMassOne.lean#L214-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityOfMassOne.lean#L214-L218

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_53.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalLatticeCompactOpenUnitVolumeStatement
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_7f.hex_6a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IntegralAlmostAllPlaces
import Definitions.hex_fd.hex_6f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensitiesBoundedAlmostAll
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_3b.hex_ed.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilFormulaRange
import Definitions.hex_96.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TmulAlgebraMap
import Definitions.hex_fb.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityOfMassOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open PositivityTheory.SiegelWeilFormula.Densx PositivityTheory.Rg.Base1
open scoped TensorProduct ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankOneLoc
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [Field R] [Algebra F R]
  {b2 : Module.Basis (Fin 2) F E} {δ : E} {D : F} {t : R}

theorem GlobalTheory.CompanionTheory.RankOneLoc.wv_norm (σ : E →ₐ[F] E) (hσ : σ δ = -δ) (hD : δ * δ = algebraMap F E D) (ht : algebraMap F R D = t * t)
    (h2 : (2 : R) ≠ 0) (ht0 : t ≠ 0) (p q : R) :
    sigR R σ (wv F δ t p q) * wv F δ t p q = (p * q) ⊗ₜ[F] (1 : E) := by sorry
