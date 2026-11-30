-- Prove2me | Theorems.hex_0c.hex_d7.Thm_GlobalTheory_CompanionTheory_NewtonStep_isUnit_or_of_add_quot
-- name    : GlobalTheory.CompanionTheory.NewtonStep.isUnit_or_of_add_quot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:59:51.491062+00:00
-- url     : https://prove2.me/theorems/0cd7bdf3-7a87-576a-8f32-3b5e546f58e1
-- title:
--   Newton Step: is Unit or of add quot
-- statement:
--   The Newton Step construction uses the is Unit or of add quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewtonApproximationOfDichotomy.lean#L11-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewtonApproximationOfDichotomy.lean#L11-L39

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_62.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialRootsOfClosedQuotientStatement
import Definitions.hex_7e.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyClosedUnitCoefficientRootStatement
import Definitions.hex_61.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonPolygonSlopeExistenceStatement
import Definitions.hex_1c.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonApproximationOfDichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewtonStep

theorem GlobalTheory.CompanionTheory.NewtonStep.isUnit_or_of_add_quot {S : Type} [CommRing S] (ϖ : S)
    (hj : ϖ ∈ (⊥ : Ideal S).jacobson) (hD : Dich ϖ) (a b : S ⧸ Ideal.span {ϖ ^ 2})
    (h : IsUnit (a + b)) : IsUnit a ∨ IsUnit b := by sorry
