-- Prove2me | Theorems.hex_31.hex_8a.Thm_GlobalTheory_QuotGlue_exists_comp
-- name    : GlobalTheory.QuotGlue.exists_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:05:59.393547+00:00
-- url     : https://prove2.me/theorems/318acaef-bc11-537d-b09f-05e05c2d6234
-- title:
--   Quot Glue: exists comp
-- statement:
--   The Quot Glue construction uses the exists comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HeckeQuotientOfOpenCoverReducedBase.lean#L228-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HeckeQuotientOfOpenCoverReducedBase.lean#L228-L231

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_26.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsogOfSurjectiveBaseChange
import Definitions.hex_50.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsogenyPullbackHeckeModuliObject
import Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeOfIsPullback
import Definitions.hex_97.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientClassifyingMapIsogenyUniqueStatement
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_a3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientOfOpenCoverReducedBase
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp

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
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
noncomputable section
open GlobalTheory GlobalTheory.QuotGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}

theorem GlobalTheory.QuotGlue.exists_comp {S S' S'' : Scheme.{0}} {s : S ⟶ Sp (KA l)} {s' : S' ⟶ Sp (KA l)} {s'' : S'' ⟶ Sp (KA l)}
    {o : Ob D l s} {o' : Ob D l s'} {o'' : Ob D l s''} {f : S' ⟶ S} {f' : S'' ⟶ S'} (m : ObjMap o' o f)
    (m' : ObjMap o'' o' f') : ∃ m'' : ObjMap o'' o (f' ≫ f), m''.cm.F = m'.cm.F ≫ m.cm.F := by sorry
