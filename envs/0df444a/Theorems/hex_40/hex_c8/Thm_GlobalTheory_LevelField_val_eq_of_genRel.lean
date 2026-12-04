-- Prove2me | Theorems.hex_40.hex_c8.Thm_GlobalTheory_LevelField_val_eq_of_genRel
-- name    : GlobalTheory.LevelField.val_eq_of_genRel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:45:51.47926+00:00
-- url     : https://prove2.me/theorems/40c84a00-7409-524f-83b4-39318820fbd0
-- title:
--   Level Field: val eq of gen Rel
-- statement:
--   The Level Field construction uses the val eq of gen Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/LevelConditionOfOneAlgClosedField.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/LevelConditionOfOneAlgClosedField.lean#L31-L44

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfPoints
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_24.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LevelConditionOfOneAlgClosedField
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
noncomputable section
open GlobalTheory GlobalTheory.LevelField
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ArcDataDescent

theorem GlobalTheory.LevelField.val_eq_of_genRel {F : Type} [Field F] {B B₀ : Scheme.{0}} {M : LB B} {M₀ : LB B₀} (hM₀ : M₀.IsLB)
    {φ : B ⟶ B₀} {w : LB.Iso M (M₀.pull φ)} {K : Type} [Fintype K] {pt pt' : K → (Sp F ⟶ B)} {pt₀ : K → (Sp F ⟶ B₀)}
    {ε : K → ℤ} {t : LB.Gen (LB.LinComb M pt ε)} {t' : LB.Gen (LB.LinComb M pt' ε)}
    {t₀ : LB.Gen (LB.LinComb M₀ pt₀ ε)} {x : F} (hp : pt = pt') (h : GenRel w t t₀ x) (h' : GenRel w t' t₀ x)
    (z : Sp F) {J} (hJ : Good M z J) : val t (𝟙 _) z J = val t' (𝟙 _) z J := by sorry
