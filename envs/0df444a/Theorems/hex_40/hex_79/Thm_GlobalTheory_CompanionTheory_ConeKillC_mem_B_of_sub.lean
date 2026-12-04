-- Prove2me | Theorems.hex_40.hex_79.Thm_GlobalTheory_CompanionTheory_ConeKillC_mem_B_of_sub
-- name    : GlobalTheory.CompanionTheory.ConeKillC.mem_B_of_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T13:21:11.446454+00:00
-- url     : https://prove2.me/theorems/40790dbb-8a4f-54ca-a715-2b57006aaae8
-- title:
--   Cone Kill C: mem B of sub
-- statement:
--   The Cone Kill C construction uses the mem B of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBOfSub.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBOfSub.lean#L48-L49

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

theorem GlobalTheory.CompanionTheory.ConeKillC.mem_B_of_sub {n : ℕ} (h : Subsingleton (K.H n)) (x : K.X n) (hx : K.d n x = 0) : x ∈ K.B n := by sorry
