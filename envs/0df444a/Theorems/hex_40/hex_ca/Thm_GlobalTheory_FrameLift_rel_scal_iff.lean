-- Prove2me | Theorems.hex_40.hex_ca.Thm_GlobalTheory_FrameLift_rel_scal_iff
-- name    : GlobalTheory.FrameLift.rel_scal_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:48:06.688884+00:00
-- url     : https://prove2.me/theorems/40ca81cf-158c-58c8-9679-7a48ad95c123
-- title:
--   Frame Lift: rel scal iff
-- statement:
--   The Frame Lift construction uses the rel scal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FramedPointsLiftToLevelCover.lean#L244-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FramedPointsLiftToLevelCover.lean#L244-L265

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
variable {L : LB A} {L₂ : LB A₂} {φ : A₂ ⟶ A}

theorem GlobalTheory.FrameLift.rel_scal_iff (hL : L.IsLB) (hL₂ : L₂.IsLB) {w : LB.Iso L₂ (L.pull φ)} {q₂ : Y₂ ⟶ A₂} {q : Y ⟶ A}
    {p : Y₂ ⟶ Y} (hp : p ≫ q = q₂ ≫ φ) {n : Y ⟶ Y₂} (hn : n ≫ p = 𝟙 _) {b : Y ⟶ B} {b₂ : Y₂ ⟶ B} (hb : p ≫ b = b₂)
    (a : Γ(B, ⊤)) {s₂ s₂' : LB.Sec (LOne L₂ q₂)} {s s' : LB.Sec (LOne L q)} (H : Rel w p s₂ s) (H' : Rel w p s₂' s') :
    (∀ (Z : Scheme.{0}) (r : Z ⟶ Y₂) (z : Z) (j : L₂.ι), q₂ (r z) ∈ L₂.U j →
      sv s₂' r z j = gs (r ≫ b₂) z ⊤ a * sv s₂ r z j) ↔
    ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (i : L.ι), q (r z) ∈ L.U i →
      sv s' r z i = gs (r ≫ b) z ⊤ a * sv s r z i := by sorry
