-- Prove2me | Theorems.hex_29.hex_61.Thm_GlobalTheory_CompanionTheory_FlatW_flat_AW
-- name    : GlobalTheory.CompanionTheory.FlatW.flat_AW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:38:50.569632+00:00
-- url     : https://prove2.me/theorems/2961bc19-d3a0-55a5-aa0a-88e20f476d1f
-- title:
--   Flat W: flat AW
-- statement:
--   The Flat W construction uses the flat AW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittAcrisFlat.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittAcrisFlat.lean#L18-L32

import Mathlib
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_1d.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittAcrisFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlatW

theorem GlobalTheory.CompanionTheory.FlatW.flat_AW {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : CrystallineSemistableComparison.Res l K) :
    Module.Flat (WittVector l r.k) (CrystallineSemistableComparison.Pb.AW r) := by sorry
