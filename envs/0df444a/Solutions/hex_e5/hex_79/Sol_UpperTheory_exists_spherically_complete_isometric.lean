-- Prove2me | solution 1 for UpperTheory.exists_spherically_complete_isometric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T06:50:17.691029+00:00
-- url     : https://prove2.me/submissions/eac35092-e470-460c-8a4c-9c2191511006

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_63.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDiscreteValuationRingIntO
import Definitions.hex_b8.hex_f4.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsSphericallyCompleteIsometric
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_89.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_norm_p
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_c6.hex_06.Thm_GlobalTheory_LocM_Cht_CompletedClosure_exists_scf_equiv
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_ae.hex_fc.Thm_GlobalTheory_PadicComplexHost_norm_p
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_e7.hex_92.Thm_GlobalTheory_SmallClosedField_mk_le_of_denseRange
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical
private theorem mk_padicComplex_le (p : ℕ) [Fact p.Prime] : Cardinal.mk ℂ_[p] ≤ Cardinal.continuum := by
  have hQ : Cardinal.mk ℚ_[p] ≤ Cardinal.continuum := by
    have hd : DenseRange ((↑) : ℚ → ℚ_[p]) := Padic.denseRange_ratCast p
    refine (GlobalTheory.SmallClosedField.mk_le_of_denseRange _ hd).trans ?_
    refine (Cardinal.power_le_power_right (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum)).trans
      Cardinal.continuum_power_aleph0.le
  have hA : Cardinal.mk (PadicAlgCl p) ≤ Cardinal.continuum :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans (max_le hQ Cardinal.aleph0_le_continuum)
  have hd : DenseRange ((↑) : PadicAlgCl p → ℂ_[p]) := UniformSpace.Completion.denseRange_coe
  refine (GlobalTheory.SmallClosedField.mk_le_of_denseRange _ hd).trans ?_
  exact (Cardinal.power_le_power_right hA).trans Cardinal.continuum_power_aleph0.le
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical
namespace UpperTheory
theorem _root_.solution :
    ∀ (p : ℕ) [Fact p.Prime], ∃ (C : Formalism.MainNotions.DIV.Cons.SCF p) (j : ℂ_[p] ≃+* ↥C.S), ∀ a, ‖j a‖ = ‖a‖ := by
  intro p _
  have hnp : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]
  obtain ⟨D, e, he, hs⟩ := GlobalTheory.LocM.Cht.CompletedClosure.exists_scf_equiv hnp (mk_padicComplex_le p)
  exact ⟨D, RingEquiv.ofBijective e ⟨e.injective, hs⟩, he⟩
end UpperTheory
