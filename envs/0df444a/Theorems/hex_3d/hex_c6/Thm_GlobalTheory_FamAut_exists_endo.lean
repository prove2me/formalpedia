-- Prove2me | Theorems.hex_3d.hex_c6.Thm_GlobalTheory_FamAut_exists_endo
-- name    : GlobalTheory.FamAut.exists_endo
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:10:53.412165+00:00
-- url     : https://prove2.me/theorems/3dc67a74-127d-5b21-81b6-e3f04864422a
-- title:
--   Fam Aut: exists endo
-- statement:
--   The Fam Aut construction uses the exists endo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FullLevelChangeActsOnUnitaryFamily.lean#L75-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FullLevelChangeActsOnUnitaryFamily.lean#L75-L98

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientSubringDedekindCompatibleEmbed
import Definitions.hex_88.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjDescendLowerLevel
import Definitions.hex_db.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MinimalAndDimLe
import Definitions.hex_31.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullObjOfObj
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_8b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjMapIdCompCancel
import Definitions.hex_53.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullLevelChangeActsOnUnitaryFamily
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
open GlobalTheory GlobalTheory.FamAut
open GlobalTheory.LevelFibre
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}

theorem GlobalTheory.FamAut.exists_endo {n N : ℕ} {MM X : Scheme.{0}} [IsLocallyNoetherian MM] {sM : MM ⟶ Sp (RZ H n N)} {tM : SAB H MM}
    {lev : D.La → (𝟙_ (Over MM) ⟶ tM.G)} (F : FamCore D sM tM lev) {tX : SAB H X}
    {lv : D.La → (𝟙_ (Over X) ⟶ tX.G)} {a : X ⟶ MM} (ν₀ : SABMap tX tM a)
    (h₀ : ∀ x, (lv x).left ≫ ν₀.φ = a ≫ (lev x).left)
    (hl : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (x : Sp k ⟶ MM), ∃ y, y ≫ a = x)
    {r : X ⟶ X} (ν : SABMap tX tX r) {g : D.La → D.La} (hg : ∀ x y, ∃ b, g (x + y) - (g x + g y) = N • b)
    (hg' : ∀ x, ∃ b, g (N • x) = N • b) (hν : ∀ x, (lv (g x)).left ≫ ν.φ = r ≫ (lv x).left)
    (σ : RZ H n N ≃+* RZ H n N) (hr : r ≫ a ≫ sM = a ≫ sM ≫ spMap σ.toRingHom) :
    ∃ (ρ : MM ⟶ MM) (ν' : SABMap tM tM ρ), ρ ≫ sM = sM ≫ spMap σ.toRingHom ∧
      ∀ x, (lev (g x)).left ≫ ν'.φ = ρ ≫ (lev x).left := by sorry
