-- Prove2me | Theorems.hex_2f.hex_69.Thm_GlobalTheory_CompanionTheory_ConeZarCap_iSup_wch
-- name    : GlobalTheory.CompanionTheory.ConeZarCap.iSup_wch
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:08:40.22276+00:00
-- url     : https://prove2.me/theorems/2f69f10f-0ba4-53c4-a527-38a1a528a9b2
-- title:
--   Cone Zar Cap: i Sup wch
-- statement:
--   The Cone Zar Cap construction uses the i Sup wch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartRestrictPullBijective.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartRestrictPullBijective.lean#L36-L40

import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
import Definitions.hex_28.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenFiniteInfIff
import Definitions.hex_04.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartRestrictPullBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZarCap
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GlobalTheory.CompanionTheory.ConeZarCap.iSup_wch {K : Type} [Field K] {X : Scheme.{0}} (N : ℕ) (i : X ⟶ PSpace K N) : (⨆ j, wch i j) = ⊤ := by sorry
