-- Prove2me | Theorems.hex_1d.hex_dd.Thm_GlobalTheory_CompanionTheory_OneSurjC_dh_bd
-- name    : GlobalTheory.CompanionTheory.OneSurjC.dh_bd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:34:59.632968+00:00
-- url     : https://prove2.me/theorems/1ddd9490-94ed-589c-a212-1ba1cb5c6625
-- title:
--   One Surj C: dh bd
-- statement:
--   The One Surj C construction uses the dh bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L171-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L171-L186

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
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
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R}

theorem GlobalTheory.CompanionTheory.OneSurjC.dh_bd {y : ∀ p q, K.X p q} (hD : K.D y = 0) (p a : ℕ) : K.dh p a (y p a) ∈ (K.col (p + 1)).B a := by sorry
