-- Prove2me | Theorems.hex_39.hex_fd.Thm_GlobalTheory_AbCoh_PrimForm_prim_of_axes
-- name    : GlobalTheory.AbCoh.PrimForm.prim_of_axes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T06:38:53.128313+00:00
-- url     : https://prove2.me/theorems/39fdd362-b0e8-5459-a995-caade97674c9
-- title:
--   Prim Form: prim of axes
-- statement:
--   The Prim Form construction uses the prim of axes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimOfAxes.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimOfAxes.lean#L34-L43

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_bd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafCohomologyPullbackCompCupId
import Definitions.hex_62.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommAlgFunctorCohomologyTwoEqZeroOfIsInitial
import Definitions.hex_54.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimOfAxes
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AbCoh GlobalTheory.AbCoh.PrimForm
variable {R : Type} [CommRing R]

theorem GlobalTheory.AbCoh.PrimForm.prim_of_axes (A : Over (Sp R)) [GrpObj A]
    (H : ∀ y : GlobForm (A ⊗ A).hom, pF (lift (𝟙 A) (toUnit A ≫ η[A])) y = 0 →
      pF (lift (toUnit A ≫ η[A]) (𝟙 A)) y = 0 → y = 0) : PrimF A := by sorry
