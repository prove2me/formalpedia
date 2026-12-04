-- Prove2me | Theorems.hex_1b.hex_50.Thm_GlobalTheory_CompanionTheory_TensStep_isNilpotent_om
-- name    : GlobalTheory.CompanionTheory.TensStep.isNilpotent_om
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:11:58.970007+00:00
-- url     : https://prove2.me/theorems/1b50eabd-d1e6-5b48-90aa-651bd35f9ffb
-- title:
--   Tens Step: is Nilpotent om
-- statement:
--   The Tens Step construction uses the is Nilpotent om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetTensorDecomposition.lean#L266-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetTensorDecomposition.lean#L266-L305

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_b7.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_AntisymmetrizedProductEqFactorialSmulQdet
import Definitions.hex_ca.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_HermitianCharacters_CharacteristicIdentity
import Definitions.hex_33.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetTensorDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensStep
open GlobalTheory.CompanionTheory.Inh.CharId Formalism.REAL CompanionTheory.RgExh
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.TensStep.isNilpotent_om (m : ℕ) (M : GMod (m + 1)) (χ : Fin (m + 1) → ℂ) (h : HasChar M χ) :
    IsNilpotent (aeval (om M) (∏ s, (X - C (χ s - (((m + 1 : ℕ) : ℂ) - 1) / 2)))) := by sorry
