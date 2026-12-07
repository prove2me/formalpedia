-- Prove2me | Theorems.hex_13.hex_07.Thm_GlobalTheory_CompanionTheory_MPDict_isHermRep_pullback_hermitian_O1
-- name    : GlobalTheory.CompanionTheory.MPDict.isHermRep_pullback_hermitian_O1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:53:21.049104+00:00
-- url     : https://prove2.me/theorems/1307f08d-edd0-59da-b659-ec9de18ad872
-- title:
--   MPDict: is Herm Rep pullback hermitian O1
-- statement:
--   The MPDict construction uses the is Herm Rep pullback hermitian O1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianO1PullbackFubiniStudyMetric.lean#L114-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianO1PullbackFubiniStudyMetric.lean#L114-L157

import Mathlib
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_0b.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianO1PullbackFubiniStudyMetric
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_7e.hex_b2.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_toSpecBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict
open GlobalTheory
open GlobalTheory.CompanionTheory.MPDict.Inhab

theorem GlobalTheory.CompanionTheory.MPDict.isHermRep_pullback_hermitian_O1 : ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (k : Fin (m + 1)), IsHermRep ((hermitianTwistingSheaf ℤ (n k)).pull (prB n k) (pr_toSpecBase ℤ m n k)) (Geo.HermLine.ofMetrics (fun k => Geo.fsMetric (Bk n k)) (Pi.single k 1)) := by sorry
