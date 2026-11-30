-- Prove2me | Theorems.hex_3d.hex_0e.Thm_P2M_GlobalTheory_CompanionTheory_GeoAlgInd_homogenize_isHomogeneous__61898e1c3faa
-- name    : P2M_GlobalTheory_CompanionTheory_GeoAlgInd_homogenize_isHomogeneous__61898e1c3faa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:53:43.30056+00:00
-- url     : https://prove2.me/theorems/3d0e38bc-64cf-5b7c-aa64-aae3cb008b7d
-- title:
--   P2 M Global Theory Companion Theory Geo Alg Ind homogenize is Homogeneous  61898e1c3faa: P2 M Global Theory Companion Theory Geo Alg Ind homogenize is Homogeneous  61898e1c3faa
-- statement:
--   The P2 M Global Theory Companion Theory Geo Alg Ind homogenize is Homogeneous  61898e1c3faa construction uses the P2 M Global Theory Companion Theory Geo Alg Ind homogenize is Homogeneous  61898e1c3faa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraicallyIndependentCoords.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraicallyIndependentCoords.lean#L31-L38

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

theorem P2M_GlobalTheory_CompanionTheory_GeoAlgInd_homogenize_isHomogeneous__61898e1c3faa {K : Type} [Field K] {d D : ℕ} {P : MvPolynomial (Fin d) K} (hD : P.totalDegree ≤ D) :
    (homogP D P).IsHomogeneous D := by sorry

alias «GlobalTheory».«CompanionTheory».«GeoAlgInd».«homogenize_isHomogeneous₂» := P2M_GlobalTheory_CompanionTheory_GeoAlgInd_homogenize_isHomogeneous__61898e1c3faa
