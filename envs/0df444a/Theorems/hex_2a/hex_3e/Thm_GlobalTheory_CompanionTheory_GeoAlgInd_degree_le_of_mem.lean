-- Prove2me | Theorems.hex_2a.hex_3e.Thm_GlobalTheory_CompanionTheory_GeoAlgInd_degree_le_of_mem
-- name    : GlobalTheory.CompanionTheory.GeoAlgInd.degree_le_of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:52:41.694495+00:00
-- url     : https://prove2.me/theorems/2a3ef464-d81e-566a-b3a3-074d6ea1aff5
-- title:
--   Geo Alg Ind: degree le of mem
-- statement:
--   The Geo Alg Ind construction uses the degree le of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraicallyIndependentCoords.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraicallyIndependentCoords.lean#L24-L29

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHomogeneousIdealOfEvalZero
import Definitions.hex_12.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicallyIndependentCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoAlgInd
open MvPolynomial

theorem GlobalTheory.CompanionTheory.GeoAlgInd.degree_le_of_mem {K : Type} [Field K] {d D : ℕ} {P : MvPolynomial (Fin d) K} (hD : P.totalDegree ≤ D)
    {α : Fin d →₀ ℕ} (hα : α ∈ P.support) : α.degree ≤ D := by sorry
