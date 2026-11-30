-- Prove2me | Theorems.hex_41.hex_48.Thm_GlobalTheory_CompanionTheory_RootsUpToUnits_normal_form
-- name    : GlobalTheory.CompanionTheory.RootsUpToUnits.normal_form
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:24:55.276587+00:00
-- url     : https://prove2.me/theorems/41485102-ac8e-4319-acf2-5f90b8dfd834
-- title:
--   Roots Up To Units: normal form
-- statement:
--   The Roots Up To Units construction uses the normal form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolynomialRootsOfClosedQuotient.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolynomialRootsOfClosedQuotient.lean#L14-L23

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_2d.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialRootsOfClosedQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootsUpToUnits

theorem GlobalTheory.CompanionTheory.RootsUpToUnits.normal_form {S : Type} [CommRing S] (ϖ : S) (h : ∀ f : S, ϖ ∣ f ∨ f ∣ ϖ) (f : S) (M : ℕ) :
    ϖ ^ M ∣ f ∨ ∃ (j : ℕ) (f' : S), f = ϖ ^ j * f' ∧ f' ∣ ϖ := by sorry
