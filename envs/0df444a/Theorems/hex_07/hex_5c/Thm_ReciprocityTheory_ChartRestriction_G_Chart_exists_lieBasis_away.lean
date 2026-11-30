-- Prove2me | Theorems.hex_07.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_lieBasis_away
-- name    : ReciprocityTheory.ChartRestriction.G.Chart.exists_lieBasis_away
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:36:32.681742+00:00
-- url     : https://prove2.me/theorems/075c1f83-c5c1-59e4-846b-833cb4c10512
-- title:
--   Chart: exists lie Basis away
-- statement:
--   The Chart construction uses the exists lie Basis away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/Spread.lean#L164-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/Spread.lean#L164-L186

import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]

theorem ReciprocityTheory.ChartRestriction.G.Chart.exists_lieBasis_away [Smooth G.hom] (C : Chart G) (p : Ideal R) [p.IsPrime] :
    ∃ g ∉ p, ∃ (n : ℕ) (v : Fin n → (Geo.Tor.epsR (Localization.Away g) ⟶ Gs G g)), Geo.Tor.IsLieBasis v := by sorry
