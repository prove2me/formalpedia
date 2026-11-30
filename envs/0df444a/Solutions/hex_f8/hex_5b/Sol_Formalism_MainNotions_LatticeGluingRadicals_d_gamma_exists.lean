-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_gamma_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:16:12.173639+00:00
-- url     : https://prove2.me/submissions/96251be5-0b03-43b6-9e63-b9118ec1b09d

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_37.hex_43.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_sg_add
import Theorems.hex_7a.hex_45.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_map_X
import Theorems.hex_21.hex_a4.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_sg_smul
import Theorems.hex_88.hex_25.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_sg_shift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Λ : Formalism.MainNotions.S.UnitaryVolumeMass.Lt D} {T T' : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {F : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T} {F' F'' : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T'}
    {β : (hS D).V ≃ₗ[D.host.E] (hS D).V} {g : ℕ}
    (h2' : Formalism.MainNotions.S.UnitaryVolumeMass.Lem2 D Λ T T' F F') (h2'' : Formalism.MainNotions.S.UnitaryVolumeMass.Lem2 D Λ T T' F F'')
    (hp : IsPair Λ F F' F'' β g) (hN : d_NormalsAgree Λ F F' F'' β) :
    ∃ a b c d : D.host.E, d_IsGamma Λ F F' F'' β a b c d := by
  obtain ⟨u, hu, u', hu', h10⟩ := h2'.2.2.1 1 0
  obtain ⟨w, hw, w', hw', h01⟩ := h2'.2.2.1 0 1
  obtain ⟨p, hp1, -⟩ := h2''.1 u (hN.1 u hu) (β u') (hN.2 u' hu')
  obtain ⟨q, hq1, -⟩ := h2''.1 w (hN.1 w hw) (β w') (hN.2 w' hw')
  refine ⟨p.1, q.1, p.2, q.2, ?_⟩
  intro y1 hy1 y2 hy2 y1' hy1' y2'' hy2'' hx hx'' al al' h
  have hlin' := d_sg_add (d_sg_smul al h10) (d_sg_smul al' h01)
  simp only [mul_one, mul_zero, add_zero, zero_add] at hlin'
  have hii := h2'.2.1 y1 hy1 (al • u + al' • w)
    (add_mem (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hw)) y1' hy1' (al • u' + al' • w')
    (add_mem (Submodule.smul_mem _ _ hu') (Submodule.smul_mem _ _ hw')) al al' h hlin'
  have hlin'' := d_sg_add (d_sg_smul al hp1) (d_sg_smul al' hq1)
  have hX : y2 - (al • u + al' • w) ∈ Xsp F := by
    have := Submodule.sub_mem _ hii.1 hx
    have e : y1 - (al • u + al' • w) - (y1 - y2) = y2 - (al • u + al' • w) := by abel
    rwa [e] at this
  have hX'' : y2'' - (al • β u' + al' • β w') ∈ Xsp F'' := by
    have h1 : β (y1' - (al • u' + al' • w')) ∈ Xsp F'' := by
      rw [← d_map_X hp]
      exact ⟨_, hii.2, rfl⟩
    have := Submodule.add_mem _ hx'' h1
    have e : y2'' - β y1' + β (y1' - (al • u' + al' • w')) = y2'' - (al • β u' + al' • β w') := by
      simp only [map_sub, map_add, map_smul]
      abel
    rwa [e] at this
  have hfin := d_sg_shift hlin'' hX hX''
  have e1 : al • u + al' • w + (y2 - (al • u + al' • w)) = y2 := by abel
  have e2 : al • β u' + al' • β w' + (y2'' - (al • β u' + al' • β w')) = y2'' := by abel
  rw [e1, e2] at hfin
  have e3 : p.1 * al + q.1 * al' = al * p.1 + al' * q.1 := by ring
  have e4 : p.2 * al + q.2 * al' = al * p.2 + al' * q.2 := by ring
  rw [e3, e4]
  exact hfin
end Formalism.MainNotions.LatticeGluingRadicals
