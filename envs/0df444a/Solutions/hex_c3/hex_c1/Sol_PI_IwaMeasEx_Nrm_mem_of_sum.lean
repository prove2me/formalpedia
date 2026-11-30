-- Prove2me | solution 1 for PI.IwaMeasEx.Nrm.mem_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:50:46.158634+00:00
-- url     : https://prove2.me/submissions/b32a1daa-6129-4a32-8126-04269008c5b7

import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
import Theorems.hex_fc.hex_53.Thm_PI_IwaMeasEx_Nrm_IntAf_approx
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d8.hex_6c.Thm_PI_IwaMeasEx_AfT_isUnit_natCast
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
open PI PI.IwaMeasEx PI.IwaMeasEx.Nrm
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open Formalism.MainNotions.S
open Formalism.L2.S.S7.GLOne
variable (I : AutInst)
namespace PI.IwaMeasEx.Nrm
theorem _root_.solution (𝔡 : FractionalIdeal (𝓞 I.E)⁰ I.E) (d : I.E) (hd : d ∈ (𝔡 : Submodule (𝓞 I.E) I.E))
    (hd0 : d ≠ 0) {k : ℕ} (c : Fin k → I.E) (hc : ∀ i, c i ∈ (𝔡 : Submodule (𝓞 I.E) I.E))
    (s : Fin k → AEf I) (hs : ∀ i, s i ∈ IntAf I.F I.E) (x : I.E)
    (hx : iE I x = ∑ i, iE I (c i) * s i) : x ∈ (𝔡 : Submodule (𝓞 I.E) I.E) := by
  obtain ⟨r, hr, hrint⟩ := 𝔡.isFractional
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  set ρ : I.E := algebraMap (𝓞 I.E) I.E r with hρ
  have hρ0 : ρ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 I.E) I.E)).mpr hr0
  have hint : ∀ b ∈ (𝔡 : Submodule (𝓞 I.E) I.E), ρ * b ∈ Formalism.UG.intOE I.E := by
    intro b hb
    obtain ⟨y, hy⟩ := hrint b hb
    refine ⟨y, ?_⟩
    rw [hy, Algebra.smul_def]

  obtain ⟨rd, hrd⟩ := hint d hd
  have hrd0 : rd ≠ 0 := by
    rintro rfl
    rw [map_zero] at hrd
    exact mul_ne_zero hρ0 hd0 hrd.symm
  set M : ℕ := Ideal.absNorm (Ideal.span {rd}) with hMdef
  have hM : 1 ≤ M := by
    have : Ideal.absNorm (Ideal.span {rd}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hrd0
    omega
  obtain ⟨c0, hc0⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {rd}))
  have hME : (M : I.E) = ρ * d * algebraMap (𝓞 I.E) I.E c0 := by
    have := congrArg (algebraMap (𝓞 I.E) I.E) hc0
    rw [map_mul, map_natCast, hrd] at this
    rw [← this, mul_comm]
  have hMne : (M : I.E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)

  choose a ha z hz hsz using fun i => IntAf_approx (F := I.F) (E := I.E) M hM (s i) (hs i)
  have hx2 : iE I (ρ * (x - ∑ i, c i * a i)) = (M : AEf I) * ∑ i, iE I (ρ * c i) * z i := by
    rw [map_mul, map_sub, hx, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsz i]
    simp only [map_mul]
    ring
  set y : I.E := ρ * (x - ∑ i, c i * a i) with hy
  have hyM : iE I (y / M) ∈ IntAf I.F I.E := by
    have e : iE I (y / M) = ∑ i, iE I (ρ * c i) * z i := by
      have hMA : IsUnit (M : AEf I) := AfT.isUnit_natCast I M hM
      apply hMA.mul_left_cancel
      rw [← hx2, ← map_natCast (iE I) M, ← map_mul]
      congr 1
      field_simp
    rw [e]
    exact sum_mem fun i _ => mul_mem (inclE_mem (hint _ (hc i))) (hz i)
  obtain ⟨w, hw⟩ := mem_intOE _ hyM

  have hsub : x - ∑ i, c i * a i = (c0 * w) • d := by
    rw [Algebra.smul_def, map_mul, hw]
    have : y = (M : I.E) * (y / M) := by field_simp
    have hyρ : x - ∑ i, c i * a i = y / ρ := by rw [hy]; field_simp
    rw [hyρ, this, hME]
    field_simp
  have hsum : ∑ i, c i * a i ∈ (𝔡 : Submodule (𝓞 I.E) I.E) := by
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨ai, hai⟩ := ha i
    rw [← hai, mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hc i)
  have : x = (x - ∑ i, c i * a i) + ∑ i, c i * a i := by ring
  rw [this, hsub]
  exact add_mem (Submodule.smul_mem _ _ hd) hsum
end PI.IwaMeasEx.Nrm
