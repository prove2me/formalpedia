-- Prove2me | Theorems.hex_04.hex_a5.Thm_GlobalTheory_CompanionTheory_EdgeRoot_etRoot_of_spec
-- name    : GlobalTheory.CompanionTheory.EdgeRoot.etRoot_of_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:27:20.505422+00:00
-- url     : https://prove2.me/theorems/04a5d9b1-8dba-5ca2-8a5e-3fa7cb905df1
-- title:
--   Edge Root: et Root of spec
-- statement:
--   The Edge Root construction uses the et Root of spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KapOneEqTwGen.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KapOneEqTwGen.lean#L38-L47

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_f5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KapOneEqTwGen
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EdgeRoot

theorem GlobalTheory.CompanionTheory.EdgeRoot.etRoot_of_spec : CrystallineSemistableComparison.E.EtSpec → CrystallineSemistableComparison.E.RepRoot → CrystallineSemistableComparison.E.KapSpec → CrystallineSemistableComparison.E.EtRoot := by sorry
