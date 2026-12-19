-- Prove2me | Theorems.hex_01.hex_66.Thm_GlobalTheory_CompanionTheory_AdmDiscFin_admissible_discrete_spaces
-- name    : GlobalTheory.CompanionTheory.AdmDiscFin.admissible_discrete_spaces
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T22:17:50.525149+00:00
-- url     : https://prove2.me/theorems/01667546-e3a2-505b-b9e6-3840f5132eb1
-- title:
--   Adm Disc Fin: admissible discrete spaces
-- statement:
--   The Adm Disc Fin construction uses the admissible discrete spaces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleDiscreteSpaces.lean#L91-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleDiscreteSpaces.lean#L91-L130

import Mathlib
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_01.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TreeParts
import Definitions.hex_86.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleDiscreteSpaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdmDiscFin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {M : ℕ}

theorem GlobalTheory.CompanionTheory.AdmDiscFin.admissible_discrete_spaces : PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDisc := by sorry
