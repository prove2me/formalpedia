-- Prove2me | Theorems.hex_1c.hex_9e.Thm_GlobalTheory_CompanionTheory_RootPowLC_mem_basicOpen_of_isUnit_sub
-- name    : GlobalTheory.CompanionTheory.RootPowLC.mem_basicOpen_of_isUnit_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:27:19.554595+00:00
-- url     : https://prove2.me/theorems/1c9e88af-d246-5918-ad2a-e0d9cf5c6698
-- title:
--   Root Pow LC: mem basic Open of is Unit sub
-- statement:
--   The Root Pow LC construction uses the mem basic Open of is Unit sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBasicOpenOfIsUnitSub.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBasicOpenOfIsUnitSub.lean#L29-L36

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_6c.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBasicOpenOfIsUnitSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootPowLC

theorem GlobalTheory.CompanionTheory.RootPowLC.mem_basicOpen_of_isUnit_sub {U : Scheme.{0}} (x y : Γ(U, ⊤)) (h : IsUnit (x - y)) (u : U)
    (hx : u ∉ U.basicOpen x) : u ∈ U.basicOpen y := by sorry
