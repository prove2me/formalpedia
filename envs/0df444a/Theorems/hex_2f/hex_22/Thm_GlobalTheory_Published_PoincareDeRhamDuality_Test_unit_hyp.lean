-- Prove2me | Theorems.hex_2f.hex_22.Thm_GlobalTheory_Published_PoincareDeRhamDuality_Test_unit_hyp
-- name    : GlobalTheory.Published.PoincareDeRhamDuality.Test.unit_hyp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:42:13.224846+00:00
-- url     : https://prove2.me/theorems/2f222b46-4309-56d3-9f9b-581af2d33416
-- title:
--   Test: unit hyp
-- statement:
--   The Test construction uses the unit hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsPerfectOfIsDual.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsPerfectOfIsDual.lean#L36-L40

import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_9c.hex_95.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CommAlgFunctorCohomologyTwoEqZeroOfIsInitial_3b80a6c8b94db137
import Definitions.hex_de.hex_c0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsPerfectOfIsDual_fc0ccd82ca571645
import Theorems.hex_a2.hex_66.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_triv
import Theorems.hex_ca.hex_a7.Thm_GlobalTheory_Published_AbelianDeRham_Test_unit_hyp
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv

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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PoincareDeRhamDuality GlobalTheory.Published.PoincareDeRhamDuality.Test
variable (R : Type) [CommRing R]

theorem GlobalTheory.Published.PoincareDeRhamDuality.Test.unit_hyp : IsAbelianScheme (𝟙_ (Over (Sp R))) ∧ SmoothOfRelativeDimension 0 (𝟙_ (Over (Sp R))).hom ∧
    IsDual (𝟙_ (Over (Sp R))) (𝟙_ (Over (Sp R))) (LB.triv _) ∧
    IsCorrForm (dp0 R) (𝟙 _) (𝟙_ (Over (Sp R))) (𝟙_ (Over (Sp R))) (LB.triv _) 0 := by sorry
