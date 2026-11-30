-- Prove2me | solution 1 for GlobalTheory.JumpDescent.descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:59:22.182612+00:00
-- url     : https://prove2.me/submissions/e0e53190-e4ff-4b0c-bf99-d153ee84dc17

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_b3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescent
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
open GlobalTheory GlobalTheory.JumpDescent
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
namespace GlobalTheory.JumpDescent
theorem _root_.solution {G M Ω : Type} [Group G] [AddCommGroup M] [Field Ω] (H : Subgroup G)
    [Finite (G ⧸ H)] (A : G → M →+ M) (hA1 : ∀ x, A 1 x = x)
    (hAm : ∀ g h x, A (g * h) x = A g (A h x))
    (m : Ω → M →+ M) (hm1 : ∀ x, m 1 x = x) (hmm : ∀ a b x, m (a * b) x = m a (m b x))
    (hma : ∀ a b x, m (a + b) x = m a x + m b x)
    (ε : G → (Ω →* Ω)) (hεm : ∀ g h a, ε (g * h) a = ε g (ε h a)) (hε1 : ∀ a, ε 1 a = a)
    (hε : ∀ g a x, A g (m a x) = m (ε g a) (A g x))
    (S : Submonoid Ω) (hH : ∀ g, g ∈ H ↔ ∀ a ∈ S, ε g a = a)
    (F F' : AddSubgroup M) (hFA : ∀ g, ∀ x ∈ F, A g x ∈ F) (hFm : ∀ a, ∀ x ∈ F, m a x ∈ F)
    (hF'A : ∀ g, ∀ x ∈ F', A g x ∈ F') (hF'm : ∀ a, ∀ x ∈ F', m a x ∈ F')
    (hfix : ∀ y ∈ F, (∀ g, A g y = y) → y ∈ F')
    (x : M) (hx : x ∈ F) (hxH : ∀ h ∈ H, A h x = x) : x ∈ F' := by
  classical
  haveI := Fintype.ofFinite (G ⧸ H)
  have hm0 : ∀ x, m 0 x = 0 := fun x => by
    have := hma 0 0 x
    rw [add_zero] at this
    exact left_eq_add.1 this
  let T : Submodule Ω (G ⧸ H → Ω) :=
    { carrier := {v | ∑ q, m (v q) (A q.out x) ∈ F'}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, Pi.add_apply, hma, Finset.sum_add_distrib] at *
        exact F'.add_mem ha hb
      zero_mem' := by
        simp only [Set.mem_setOf_eq, Pi.zero_apply, hm0, Finset.sum_const_zero]
        exact F'.zero_mem
      smul_mem' := fun c a ha => by
        simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, hmm, ← map_sum] at *
        exact hF'm _ _ ha }
  let φ : G ⧸ H → (S →* Ω) := fun q => (ε q.out).comp S.subtype
  have hφ : Function.Injective φ := by
    intro q q' hq
    rw [← q.out_eq, ← q'.out_eq]
    apply QuotientGroup.eq.2
    rw [hH]
    intro a ha
    have h1 : ε q.out a = ε q'.out a := DFunLike.congr_fun hq ⟨a, ha⟩
    rw [hεm, ← h1, ← hεm, inv_mul_cancel, hε1]
  have hli : LinearIndependent Ω (fun q => (φ q : S → Ω)) :=
    (linearIndependent_monoidHom S Ω).comp φ hφ
  have hsp := span_flip_eq_top_iff_linearIndependent.2 hli
  have hT : T = ⊤ := by
    rw [eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    change ∑ q : G ⧸ H, m (ε q.out a) (A q.out x) ∈ F'
    simp only [← hε]
    have hz : ∀ h ∈ H, A h (m a x) = m a x := fun h hh => by
      rw [hε, hxH h hh, (hH h).1 hh a a.2]
    apply hfix _ (F.sum_mem fun q _ => hFA _ _ (hFm _ _ hx))
    intro g
    rw [map_sum, ← Equiv.sum_comp (MulAction.toPerm g) (fun q : G ⧸ H => A q.out (m a x))]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H (g * q.out)
    have h2 : (MulAction.toPerm g q : G ⧸ H) = ((g * q.out : G) : G ⧸ H) :=
      (MulAction.Quotient.mk_smul_out H g q).symm
    rw [h2, hh, hAm, hAm, hz _ h.2]
  have h1 : (Pi.single ((1 : G) : G ⧸ H) 1 : G ⧸ H → Ω) ∈ T := hT ▸ Submodule.mem_top
  change ∑ q : G ⧸ H, m ((Pi.single ((1 : G) : G ⧸ H) 1 : G ⧸ H → Ω) q) (A q.out x) ∈ F' at h1
  rw [Finset.sum_eq_single ((1 : G) : G ⧸ H) (fun q _ hq => by rw [Pi.single_eq_of_ne hq, hm0])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, hm1] at h1
  have h2 := hF'A (((1 : G) : G ⧸ H).out)⁻¹ _ h1
  rwa [← hAm, inv_mul_cancel, hA1] at h2
end GlobalTheory.JumpDescent
