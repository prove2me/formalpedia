-- Prove2me | Theorems.hex_3a.hex_c3.Thm_GlobalTheory_FrameLift_exists_move
-- name    : GlobalTheory.FrameLift.exists_move
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:21:24.044366+00:00
-- url     : https://prove2.me/theorems/3ac3f3e8-f4ee-455e-bf2d-abf553dbc108
-- title:
--   Frame Lift: exists move
-- statement:
--   The Frame Lift construction uses the exists move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FramedPointsLiftToLevelCover.lean#L49-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FramedPointsLiftToLevelCover.lean#L49-L92

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.FrameLift
open TopologicalSpace
variable {A A₂ Y Y' Y₂ B : Scheme.{0}}

theorem GlobalTheory.FrameLift.exists_move {L : LB A} {L' : LB A₂} (hL : L.IsLB) (hL' : L'.IsLB) {q : Y ⟶ A} {q' : Y' ⟶ A₂} (h : Y' ⟶ Y)
    (c : ∀ (i : L.ι) (j : L'.ι), Γ(Y', ch L' q' j ⊓ h ⁻¹ᵁ ch L q i)ˣ)
    (hc : ∀ (y : Y') i i' j j', q (h y) ∈ L.U i → q (h y) ∈ L.U i' → q' y ∈ L'.U j → q' y ∈ L'.U j' →
      gm (𝟙 Y') y _ (c i j) * gm (h ≫ q) y (L.U i ⊓ L.U i') (L.g i i') =
        gm q' y (L'.U j ⊓ L'.U j') (L'.g j j') * gm (𝟙 Y') y _ (c i' j'))
    (s : LB.Sec (LOne L q)) : ∃ s' : LB.Sec (LOne L' q'), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) i j,
      q (h (r z)) ∈ L.U i → q' (r z) ∈ L'.U j → sv s' r z j = (gm r z _ (c i j)).val * sv s (r ≫ h) z i := by sorry
