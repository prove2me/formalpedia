-- Prove2me | Theorems.hex_34.hex_25.Thm_GlobalTheory_Mum_OffClosed_exists_section
-- name    : GlobalTheory.Mum.OffClosed.exists_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:21:42.997551+00:00
-- url     : https://prove2.me/theorems/3425abf6-19e5-5f3d-b038-20bdb908291a
-- title:
--   Off Closed: exists section
-- statement:
--   The Off Closed construction uses the exists section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorOffClosedFibreDescended.lean#L23-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorOffClosedFibreDescended.lean#L23-L77

import Mathlib
import Definitions.hex_79.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenFarSet
import Definitions.hex_30.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGroupSectionsDenseInFibresStatement
import Definitions.hex_e2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorOfTheoremOfCubeTenPointsStatement
import Definitions.hex_d0.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleSpaceFibreSemiAbelianFieldPointStatement
import Definitions.hex_e9.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackPointsLiftMulInvStatement
import Definitions.hex_1c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorOffClosedFibreDescended
import Theorems.hex_59.hex_19.Thm_GlobalTheory_CompRat_FixedConst_exists_section
import Theorems.hex_b5.hex_58.Thm_GlobalTheory_ExtendLineBundle_exists_section
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_GenLimit_exists_section
import Theorems.hex_49.hex_74.Thm_GlobalTheory_GlobalLift_exists_section
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_86.hex_f7.Thm_GlobalTheory_MorAlgIdeal_exists_section
import Theorems.hex_6f.hex_19.Thm_GlobalTheory_MorAlg_exists_section
import Theorems.hex_eb.hex_40.Thm_GlobalTheory_SS_LawDef_exists_section
import Theorems.hex_56.hex_50.Thm_GlobalTheory_SS_LiftTorus_exists_section
import Theorems.hex_c8.hex_56.Thm_GlobalTheory_SS_StalkGlue_exists_section
import Theorems.hex_b1.hex_9f.Thm_GlobalTheory_SS_StrictGrp_exists_section
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_SemiAbelianDescent_exists_section
import Theorems.hex_14.hex_1f.Thm_GlobalTheory_SiegelComparison_exists_section
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_TopOfFamily_exists_section
import Theorems.hex_e6.hex_f5.Thm_GlobalTheory_TorsionSections_exists_section
import Theorems.hex_92.hex_29.Thm_GlobalTheory_UnifUniq_exists_section
import Theorems.hex_6b.hex_b1.Thm_GlobalTheory_UnitTheta_exists_section
import Theorems.hex_b1.hex_b0.Thm_GlobalTheory_WeightPoint_exists_section
import Theorems.hex_7d.hex_7f.Thm_GlobalTheory_ZH_TorsionSection_exists_section
import Theorems.hex_2a.hex_34.Thm_GlobalTheory_ZM_FamOf_exists_section
import Theorems.hex_fd.hex_45.Thm_GlobalTheory_ZM_FamilyScheme_exists_section
import Theorems.hex_43.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionDivision_exists_section

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.OffClosed

theorem GlobalTheory.Mum.OffClosed.exists_section (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hR : IsAdicComplete (maximalIdeal R) R) (G : Over (Sp R)) [GrpObj G] (hG : IsSemiAbelian G)
    (Ω : Type) [Field Ω] (x : Sp Ω ⟶ Sp R) (hx : closedPoint R ∉ Set.range x) (O : G.left.Opens) (pt : Sp Ω)
    (hO : ∃ g ∈ O, G.hom g = x pt) {J : Type} [Finite J] (k : J → (Over.mk x ⟶ G)) :
    ∃ a : 𝟙_ (Over (Sp R)) ⟶ G, ∀ i, (k i * (toUnit (Over.mk x) ≫ a)).left pt ∈ O ∧
      (k i * (toUnit (Over.mk x) ≫ a)⁻¹).left pt ∈ O := by sorry
