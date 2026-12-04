-- Prove2me | Theorems.hex_06.hex_12.Thm_GlobalTheory_CompanionTheory_ConeKillC_secM_eq
-- name    : GlobalTheory.CompanionTheory.ConeKillC.secM_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:20:19.878369+00:00
-- url     : https://prove2.me/theorems/0612d564-3336-5b5d-b7b1-3a73b2bc44c9
-- title:
--   Cone Kill C: sec M eq
-- statement:
--   The Cone Kill C construction uses the sec M eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBOfSub.lean#L206-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBOfSub.lean#L206-L237

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeKillC
universe w
variable {R : Type} [CommRing R]
variable {K L : Cx.{w} R}

theorem GlobalTheory.CompanionTheory.ConeKillC.secM_eq (t : AD K L) (u u' : NH t) (c : ℕ) (l l' : K.H c →ₗ[R] L.H c)
    (h : ∀ x hx hz, L.cls (u.h c x - u'.h c x) hz = l (K.cls x hx) - l' (K.cls x hx)) : secM t u c l = secM t u' c l' := by sorry
