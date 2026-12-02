-- Prove2me | Theorems.hex_1d.hex_86.Thm_GlobalTheory_CompanionTheory_ResSplitProof_map_res
-- name    : GlobalTheory.CompanionTheory.ResSplitProof.map_res
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:27:18.329418+00:00
-- url     : https://prove2.me/theorems/1d869b73-aae5-515f-a59f-5282190eae09
-- title:
--   Res Split Proof: map res
-- statement:
--   The Res Split Proof construction uses the map res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResSplit.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResSplit.lean#L8-L11

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_bc.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResSplit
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ResSplitProof

theorem GlobalTheory.CompanionTheory.ResSplitProof.map_res {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U)
    (x : Sec F U) : Sec.map φ (Sec.res g x) = Sec.res g (Sec.map φ x) := by sorry
