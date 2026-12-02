-- Prove2me | Theorems.hex_29.hex_74.Thm_GlobalTheory_CompanionTheory_EdgeRed_etRed
-- name    : GlobalTheory.CompanionTheory.EdgeRed.etRed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:27:18.953209+00:00
-- url     : https://prove2.me/theorems/297459ac-781e-59a0-8416-617f1a301cf2
-- title:
--   Edge Red: et Red
-- statement:
--   The Edge Red construction uses the et Red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RedResMor.lean#L48-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RedResMor.lean#L48-L62

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_ca.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedResMor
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EdgeRed
variable {C C' : Type 1} [Category.{0} C] [Category.{0} C']

theorem GlobalTheory.CompanionTheory.EdgeRed.etRed : CrystallineSemistableComparison.E.EtSpec → CrystallineSemistableComparison.E.EdgeMap → CrystallineSemistableComparison.E.RepBasic → CrystallineSemistableComparison.E.RepOp → CrystallineSemistableComparison.E.KapSpec →
    CrystallineSemistableComparison.E.KapRed → CrystallineSemistableComparison.E.EtRed := by sorry
