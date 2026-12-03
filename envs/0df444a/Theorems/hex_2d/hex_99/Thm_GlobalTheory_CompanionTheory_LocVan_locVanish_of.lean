-- Prove2me | Theorems.hex_2d.hex_99.Thm_GlobalTheory_CompanionTheory_LocVan_locVanish_of
-- name    : GlobalTheory.CompanionTheory.LocVan.locVanish_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:19:14.275303+00:00
-- url     : https://prove2.me/theorems/2d992d3c-8f48-5d1b-8006-33cbf4b05517
-- title:
--   Loc Van: loc Vanish of
-- statement:
--   The Loc Van construction uses the loc Vanish of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocVanishOf.lean#L15-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocVanishOf.lean#L15-L66

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_43.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalChangeOfVariablesStatement
import Definitions.hex_ab.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientVanishingStatement
import Definitions.hex_ed.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocVanishOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LocVan.locVanish_of (hN : NilChange) (hQ : QuotVanish) : LocVanish := by sorry
