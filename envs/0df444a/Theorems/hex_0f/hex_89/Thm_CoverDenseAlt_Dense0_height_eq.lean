-- Prove2me | Theorems.hex_0f.hex_89.Thm_CoverDenseAlt_Dense0_height_eq
-- name    : CoverDenseAlt.Dense0.height_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:56:51.353915+00:00
-- url     : https://prove2.me/theorems/0f893b99-5c78-5228-85e3-e90f8183ee0f
-- title:
--   Dense0: height eq
-- statement:
--   The Dense0 construction uses the height eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsBoundedLineHeights.lean#L103-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsBoundedLineHeights.lean#L103-L110

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
import Definitions.hex_db.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsBoundedLineHeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open CoverDenseAlt CoverDenseAlt.Dense0
open GroundTheory.Heights₂.Heights (Coord Cone blockIdx ArithVariety BlockNonzero coordField coordVec evalCone coordDeg)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {n : K → ℕ}
  (e : ∀ k, ι k ≃ Fin (n k + 1))
omit [DecidableEq K]

theorem CoverDenseAlt.Dense0.height_eq (A : HermLine ι) (hA : IsSmoothHerm A) (x : Cone n (AlgebraicClosure ℚ)) :
    lineHt A (coordField x) (back e (coordVec x)) = GroundTheory.Heights₂.Heights.height (line e A hA) x := by sorry
