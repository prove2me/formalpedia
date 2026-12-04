-- Prove2me | solution 1 for Formalism.L2.Col.exists_coordAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:54:50.893267+00:00
-- url     : https://prove2.me/submissions/da145d38-1205-4b58-8862-79e43f52e7b2

import Mathlib
import Definitions.hex_a8.hex_e5.Def_Formalism_LocalToGlobal_Columns_SmulMemTrpSet
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_81.hex_72.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_RamifiedLatticeOperatorIdentity
import Definitions.hex_a7.hex_c7.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_FourierIsometryOnNormKernel
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Theorems.hex_14.hex_93.Thm_Formalism_L2_Col_exists_locBasis
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.LogVandermondeBounds
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {N : Submodule (𝓞 E) (Sp E n)}
    (hN : Submodule.IsLattice E N) : ∃ co, CoordAt P N co := by
  classical
  obtain ⟨β, hβ, hint⟩ := exists_locBasis P hN
  let co : Sp E n → (Fin n → 𝓞 E ⧸ P.asIdeal) := fun y =>
    if y ∈ localization₂ P.asIdeal N then fun i => redP P (β.repr y i) else 0
  have hpos : ∀ y, y ∈ localization₂ P.asIdeal N → co y = fun i => redP P (β.repr y i) := fun y hy => if_pos hy
  have hsm : ∀ (a : 𝓞 E), ∀ x ∈ localization₂ P.asIdeal N, co (a • x) = Ideal.Quotient.mk P.asIdeal a • co x := by
    intro a x hx
    rw [hpos _ (Submodule.smul_mem _ a hx), hpos _ hx]
    funext i
    rw [← algebraMap_smul E a x, map_smul, Finsupp.smul_apply, smul_eq_mul, ← Algebra.smul_def,
      redP_osmul a (hint x hx i)]
    rfl
  refine ⟨co, ⟨?_, hsm, fun x hx => if_neg hx, ?_, ?_⟩⟩
  · intro x hx y hy
    rw [hpos _ (Submodule.add_mem _ hx hy), hpos _ hx, hpos _ hy]
    funext i
    rw [map_add, Finsupp.add_apply, reduction_add (hint x hx i) (hint y hy i)]
    rfl
  · intro c
    choose r hr using fun i => Ideal.Quotient.mk_surjective (c i)
    have hy0 : ∑ i, r i • β i ∈ localization₂ P.asIdeal N := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hβ i)
    have hc0 : co (∑ i, r i • β i) = c := by
      rw [hpos _ hy0]
      funext i
      have : (∑ i, r i • β i) = ∑ i, algebraMap (𝓞 E) E (r i) • β i :=
        Finset.sum_congr rfl fun i _ => (algebraMap_smul E _ _).symm
      rw [this, Module.Basis.repr_sum_self, reduction_coe, hr]
    obtain ⟨s, hs, hsy⟩ := (mem_locP _ _ _).1 hy0
    have := P.isMaximal
    obtain ⟨t', ht'⟩ := Ideal.Quotient.exists_inv (mk_ne_zero hs)
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t'
    refine ⟨t • s • ∑ i, r i • β i, N.smul_mem t hsy, ?_⟩
    rw [hsm t _ (Submodule.smul_mem _ s hy0), hsm s _ hy0, hc0, smul_smul, mul_comm, ht', one_smul]
  · intro x hx h0
    have hxl := le_locP P N hx
    rw [hpos _ hxl] at h0
    have hterm : ∀ i, β.repr x i • β i ∈ localization₂ P.asIdeal (P.asIdeal • N) := by
      intro i
      obtain ⟨r, s, hs, hrs⟩ := hint x hxl i
      have hr : r ∈ P.asIdeal := by
        have h1 := reduction_spec P hs hrs
        rw [congrFun h0 i] at h1
        simp only [Pi.zero_apply, mul_zero] at h1
        exact Ideal.Quotient.eq_zero_iff_mem.1 h1.symm
      obtain ⟨s', hs', hb⟩ := (mem_locP _ _ _).1 (hβ i)
      refine (mem_locP _ _ _).2 ⟨s * s', fun hm => (P.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
      have e : (s * s') • (β.repr x i • β i) = r • (s' • β i) := by
        rw [mul_smul, smul_comm s' (β.repr x i) (β i), ← algebraMap_smul E s, smul_smul, hrs, algebraMap_smul]
      rw [e]
      exact Submodule.smul_mem_smul hr hb
    have hsum : x ∈ localization₂ P.asIdeal (P.asIdeal • N) := by
      rw [← β.sum_repr x]
      exact Submodule.sum_mem _ fun i _ => hterm i
    obtain ⟨s, hs, hsx⟩ := (mem_locP _ _ _).1 hsum
    exact mem_smul_of_loc hx hs hsx
end Formalism.L2.Col
