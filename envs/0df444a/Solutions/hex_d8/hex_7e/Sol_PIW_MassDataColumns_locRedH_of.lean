-- Prove2me | solution 1 for PIW.MassDataColumns.locRedH_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:43:34.436248+00:00
-- url     : https://prove2.me/submissions/1f733efb-54a2-49f7-b3c3-07480cd82608

import Definitions.hex_ac.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxCount
import Definitions.hex_c9.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfSplit
import Definitions.hex_c6.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LocRed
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


section
noncomputable section
namespace PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
variable {D : D7}
private theorem isUnit_of_isUnit_map_of_surjective {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [Nontrivial S]
    (f : R →+* S) (hf : Function.Surjective f) (r : R) (hr : IsUnit (f r)) : IsUnit r := by
  obtain ⟨v, hv⟩ := hr
  obtain ⟨y, hy⟩ := hf (↑v⁻¹ : S)
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (r * y) with h | h
  · exact isUnit_of_mul_isUnit_left h
  · exfalso
    have h2 := h.map f
    rw [map_sub, map_one, map_mul, ← hv, hy, Units.mul_inv, sub_self] at h2
    exact not_isUnit_zero h2
private theorem generalLinearGroup_map_surjective_of_surjective {R S m : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [Fintype m]
    [DecidableEq m] (f : R →+* S) (hf : Function.Surjective f) :
    Function.Surjective (Matrix.GeneralLinearGroup.map (n := m) f) := by
  intro A
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact ⟨1, Units.ext (Matrix.ext fun i j => Subsingleton.elim _ _)⟩
  · have hf' := hf
    choose g hg using hf'
    let M : Matrix m m R := fun i j => g ((A : Matrix m m S) i j)
    have hM : f.mapMatrix M = (A : Matrix m m S) := by
      ext i j
      exact hg _
    have hdet : IsUnit M.det := by
      apply isUnit_of_isUnit_map_of_surjective f hf
      rw [RingHom.map_det, hM]
      exact (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
    refine ⟨((Matrix.isUnit_iff_isUnit_det M).mpr hdet).unit, ?_⟩
    apply Units.ext
    change f.mapMatrix (((Matrix.isUnit_iff_isUnit_det M).mpr hdet).unit : Matrix m m R) = _
    rw [IsUnit.unit_spec, hM]
end PIW.MassDataColumns
end
end

set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution (h : LocRedParts) : LocRedH := by
  intro D X hb hK u hm hl p
  obtain ⟨⟨π, hπs, hπk⟩, ⟨ψ, hψs, hψ⟩, hker, himu⟩ := h X hb hK u hm hl p
  let ρ : KvH X u p.1 →* GL (Fin D.R.k) (ZMod (gOf p)) :=
    (Matrix.GeneralLinearGroup.map π).comp ψ
  have hco : ∀ (x : KvH X u p.1) (i j : Fin D.R.k),
      ((ρ x : GL (Fin D.R.k) (ZMod (gOf p))) : Matrix (Fin D.R.k) (Fin D.R.k) (ZMod (gOf p))) i j =
        π (((ψ x : GL (Fin D.R.k) (MassDataIdxSteps.Op X p)) :
          Matrix (Fin D.R.k) (Fin D.R.k) (MassDataIdxSteps.Op X p)) i j) :=
    fun _ _ _ => rfl
  have hentry : ∀ (x : KvH X u p.1) (i j : Fin D.R.k),
      (((ψ x : GL (Fin D.R.k) (MassDataIdxSteps.Op X p)) :
          Matrix (Fin D.R.k) (Fin D.R.k) (MassDataIdxSteps.Op X p)) - 1) i j ∈
          Ideal.span {((gOf p : ℕ) : MassDataIdxSteps.Op X p)} ↔
        ((ρ x : GL (Fin D.R.k) (ZMod (gOf p))) : Matrix (Fin D.R.k) (Fin D.R.k) (ZMod (gOf p))) i j =
          (1 : Matrix (Fin D.R.k) (Fin D.R.k) (ZMod (gOf p))) i j := by
    intro x i j
    rw [← hπk, RingHom.mem_ker, hco, Matrix.sub_apply, map_sub, sub_eq_zero, Matrix.one_apply,
      Matrix.one_apply]
    split_ifs <;> simp
  have hρ1 : ∀ x, ρ x = 1 ↔ x ∈ KgH X u p := by
    intro x
    rw [← hψ x]
    constructor
    · intro hx i j
      exact (hentry x i j).2 (by rw [hx, Units.val_one])
    · intro hx
      apply Units.ext
      apply Matrix.ext
      intro i j
      rw [Units.val_one]
      exact (hentry x i j).1 (hx i j)
  have hρs : Function.Surjective ρ := (generalLinearGroup_map_surjective_of_surjective π hπs).comp hψs
  exact ⟨ρ, hρs, fun x hx => hker x ((hρ1 x).1 (MonoidHom.mem_ker.mp hx)), himu ρ hρs hρ1⟩
end PIW.MassDataColumns
