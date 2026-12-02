-- Prove2me | Theorems.hex_0a.hex_d5.Thm_GlobalTheory_CompanionTheory_CechPts_compOf_comp
-- name    : GlobalTheory.CompanionTheory.CechPts.compOf_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:27:26.199646+00:00
-- url     : https://prove2.me/theorems/0ad538de-6ef2-5bd0-83e1-1e28f8ec7644
-- title:
--   Cech Pts: comp Of comp
-- statement:
--   The Cech Pts construction uses the comp Of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompOfCechPt.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompOfCechPt.lean#L20-L24

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_6a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompOfCechPt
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechPts
open CategoryTheory.Limits
variable {Y X : Scheme.{0}} (f : Y ⟶ X)

theorem GlobalTheory.CompanionTheory.CechPts.compOf_comp {k : ℕ} {U : Scheme.{0}} (z : Sx (cech f) k U) (i : Fin (k + 1)) :
    compOf f z i ≫ f = baseOf f z := by sorry
