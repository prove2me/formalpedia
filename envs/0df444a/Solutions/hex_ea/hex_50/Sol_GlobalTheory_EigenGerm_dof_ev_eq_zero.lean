-- Prove2me | solution 1 for GlobalTheory.EigenGerm.dof_ev_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:42:52.008564+00:00
-- url     : https://prove2.me/submissions/a18800f8-0590-41a5-b2f7-c65680254f8f

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_e0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SubstMapAlgebraMap
import Definitions.hex_1d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InvariantDerivAlongEndo
import Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MapDofIterate
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGoodConst
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_11.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffDofSubMem
import Theorems.hex_c3.hex_6f.Thm_GlobalTheory_EigenGerm_exists_evHom
import Theorems.hex_7f.hex_d2.Thm_GlobalTheory_DerivEndo_dof_endo
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_DerivEndo_dof_smul_dir
import Theorems.hex_a4.hex_40.Thm_GlobalTheory_QuadDeriv_addOf_pt
import Theorems.hex_da.hex_8d.Thm_GlobalTheory_QuadDeriv_unit_right
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_5e.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_single_point_zero_constant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Chart ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.JetSer
open ReciprocityTheory.ChartRestriction.G.Out (scal resTop)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom isGrpPullback_pullback)
open ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EigenGerm
variable {d : ℕ} {𝒪 : Type} [CommRing 𝒪] [StarRing 𝒪]
namespace GlobalTheory.EigenGerm
theorem _root_.solution {R : Type} [CommRing R] (B : FB R d 𝒪) (a : 𝒪) (u : Fin d → R)
    (hu : (dLin (B.A.act a)).mulVec u = 0) (g : PS R 1 d) : Dof B.G.F u (ev (n := 1) ![B.A.act a] g) = 0 := by
  have hom := B.A.hom a
  rw [FGLaw.add, FGLaw.add, QuadDeriv.addOf_pt] at hom
  rw [DerivEndo.dof_endo B.G.F B.G.const (congrFun (QuadDeriv.unit_right B.G)) (B.A.act a) (B.A.const a) hom, hu]
  obtain ⟨Ψ, hΨ⟩ := exists_evHom (a := ![B.A.act a]) (single_point_zero_constant (B.A.const a))
  have := DerivEndo.dof_smul_dir B.G.F 0 u g
  rw [zero_smul, map_zero, zero_mul] at this
  rw [this, hΨ, map_zero]
end GlobalTheory.EigenGerm
