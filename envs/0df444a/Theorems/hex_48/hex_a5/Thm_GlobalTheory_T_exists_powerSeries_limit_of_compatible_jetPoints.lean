-- Prove2me | Theorems.hex_48.hex_a5.Thm_GlobalTheory_T_exists_powerSeries_limit_of_compatible_jetPoints
-- name    : GlobalTheory.T.exists_powerSeries_limit_of_compatible_jetPoints
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:05:10.408686+00:00
-- url     : https://prove2.me/theorems/48a52111-201f-5b9b-b761-76528b544be3
-- title:
--   T: exists power Series limit of compatible jet Points
-- statement:
--   The T construction uses the exists power Series limit of compatible jet Points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsPowerSeriesLimitOfCompatibleJetPointsStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsPowerSeriesLimitOfCompatibleJetPointsStatement.lean#L12-L13

import Mathlib
import Definitions.hex_77.hex_46.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPowerSeriesLimitOfCompatibleJetPoints
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPowerSeriesLimitOfCompatibleJetPointsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_powerSeries_limit_of_compatible_jetPoints : ∀ (V : Type) [CommRing V] [IsLocalRing V] (G : Over (Sp V)) (d : ℕ) (x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ G), (∀ m, Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetTrunc : Jet V (Fin 1 × Fin d) (m + 1) →ₐ[V] Jet V (Fin 1 × Fin d) m) ≫ x (m + 1) = x m) → ∃ X : limO V d 1 ⟶ G, IsLimit x X := by sorry
