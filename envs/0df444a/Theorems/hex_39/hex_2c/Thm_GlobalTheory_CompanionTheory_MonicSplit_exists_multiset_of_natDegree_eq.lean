-- Prove2me | Theorems.hex_39.hex_2c.Thm_GlobalTheory_CompanionTheory_MonicSplit_exists_multiset_of_natDegree_eq
-- name    : GlobalTheory.CompanionTheory.MonicSplit.exists_multiset_of_natDegree_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:24:45.577049+00:00
-- url     : https://prove2.me/theorems/392c8fc9-ffbb-4c3f-a92a-3bcc36f07b26
-- title:
--   Monic Split: exists multiset of nat Degree eq
-- statement:
--   The Monic Split construction uses the exists multiset of nat Degree eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsolutelyClosedPolynomialSplits.lean#L9-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsolutelyClosedPolynomialSplits.lean#L9-L33

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_12.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyClosedPolynomialSplits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MonicSplit
open Polynomial

theorem GlobalTheory.CompanionTheory.MonicSplit.exists_multiset_of_natDegree_eq {S : Type} [CommRing S] (hS : Aic S) (d : ℕ) :
    ∀ P : Polynomial S, P.Monic → P.natDegree = d →
      ∃ s : Multiset S, P = (s.map fun b => X - C b).prod := by sorry
