-- Prove2me | Theorems.hex_37.hex_dd.Thm_GlobalTheory_CompanionTheory_ConeOne_oneK_ne_zero
-- name    : GlobalTheory.CompanionTheory.ConeOne.oneK_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:39:53.16718+00:00
-- url     : https://prove2.me/theorems/37ddb52d-7a0d-5af6-9002-74f7237b7e2d
-- title:
--   Cone One: one K ne zero
-- statement:
--   The Cone One construction uses the one K ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitClassNeZeroOfNonempty.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitClassNeZeroOfNonempty.lean#L46-L53

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_e8.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitClassNeZeroOfNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory.CompanionTheory.ConeOne

theorem GlobalTheory.CompanionTheory.ConeOne.oneK_ne_zero : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)), Nonempty X →
    oneK q ≠ 0 := by sorry
