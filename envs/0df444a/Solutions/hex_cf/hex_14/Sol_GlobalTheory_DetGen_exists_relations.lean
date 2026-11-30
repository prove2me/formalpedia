-- Prove2me | solution 1 for GlobalTheory.DetGen.exists_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:12:37.933548+00:00
-- url     : https://prove2.me/submissions/4cde1b09-f207-4bed-9bcf-6608ac26d704

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLen
import Theorems.hex_e6.hex_2a.Thm_GlobalTheory_DetGen_addVal_det_le_length
import Theorems.hex_55.hex_b0.Thm_GlobalTheory_DetGen_mk_eq_zero_iff
import Theorems.hex_be.hex_17.Thm_GlobalTheory_DetGen_exists_family_span
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff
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
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open IsDiscreteValuationRing
open GlobalTheory GlobalTheory.DetGen
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.DetGen
theorem _root_.solution {A : Type} [Ring A] [Algebra O A] {d : ℕ} (ψ : A →ₐ[O] Matrix (Fin d) (Fin d) O)
    (hψ : Function.Surjective ψ) {g : ℕ} (Rel : Submodule A (Fin g → A)) :
    ∃ Θ : Fin g → Fin g → A, (∀ p, Θ p ∈ Rel) ∧
      addVal O (Matrix.det (Matrix.of fun (pa qb : Fin g × Fin d) => ψ (Θ pa.1 qb.1) pa.2 qb.2)) ≤
        Module.length O ↥(⨅ θ ∈ Rel, LinearMap.ker (∑ q : Fin g, (matKO (ψ (θ q))).comp
          (LinearMap.proj q : (Fin g → KOG O d) →ₗ[O] KOG O d))) := by
  classical
  let N : Submodule O (Fin g × Fin d → O) :=
    { carrier := {v | ∀ a, ∃ θ ∈ Rel, ∀ q a' b, ψ (θ q) a' b = if a' = a then v (q, b) else 0}
      add_mem' := by
        intro v w hv hw a
        obtain ⟨θ, hθ, h⟩ := hv a
        obtain ⟨θ', hθ', h'⟩ := hw a
        refine ⟨θ + θ', Rel.add_mem hθ hθ', fun q a' b => ?_⟩
        rw [Pi.add_apply, map_add, Matrix.add_apply, h, h']
        split_ifs <;> simp
      zero_mem' := fun a => ⟨0, Rel.zero_mem, fun q a' b => by simp⟩
      smul_mem' := by
        intro c v hv a
        obtain ⟨θ, hθ, h⟩ := hv a
        refine ⟨c • θ, Rel.smul_of_tower_mem c hθ, fun q a' b => ?_⟩
        rw [Pi.smul_apply, map_smul, Matrix.smul_apply, h]
        split_ifs <;> simp }
  have hrow : ∀ θ ∈ Rel, ∀ a₀, (fun qb : Fin g × Fin d => ψ (θ qb.1) a₀ qb.2) ∈ N := by
    intro θ hθ a₀ a
    obtain ⟨e, he⟩ := hψ (Matrix.single a a₀ 1)
    refine ⟨e • θ, Rel.smul_mem e hθ, fun q a' b => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, map_mul, he]
    split_ifs with h
    · subst h
      simp
    · exact Matrix.single_mul_apply_of_ne _ _ _ _ _ h _
  obtain ⟨r, hrN, hr⟩ := exists_family_span N
  choose θ hθ hθr using fun (p : Fin g) (a : Fin d) => hrN (p, a) a
  have hM : (Matrix.of fun (pa qb : Fin g × Fin d) => ψ ((∑ a, θ pa.1 a) qb.1) pa.2 qb.2) = Matrix.of r := by
    ext ⟨p, a⟩ ⟨q, b⟩
    simp [Finset.sum_apply, map_sum, Matrix.sum_apply, hθr]
  refine ⟨fun p => ∑ a, θ p a, fun p => Rel.sum_mem fun a _ => hθ p a, ?_⟩
  rw [hM]
  let π : (Fin g × Fin d → FractionRing O) →ₗ[O] (Fin g → KOG O d) :=
    LinearMap.pi fun q => (stdG O (FractionRing O) d).mkQ.comp
      (LinearMap.funLeft O (FractionRing O) fun b => (q, b))
  have hπ : ∀ y q, π y q = Submodule.Quotient.mk (fun b => y (q, b)) := fun _ _ => rfl
  refine addVal_det_le_length (Matrix.of r) π (fun y hy i => ?_) _ (fun y hy => ?_)
  · have := congrFun hy i.1
    rw [hπ] at this
    exact (mk_eq_zero_iff _).1 this i.2
  · let P : Submodule O (Fin g × Fin d → O) :=
      { carrier := {v | ∃ a, algebraMap O (FractionRing O) a = ∑ i, algebraMap O (FractionRing O) (v i) * y i}
        add_mem' := by
          rintro v w ⟨a, ha⟩ ⟨b, hb⟩
          exact ⟨a + b, by simp [ha, hb, add_mul, Finset.sum_add_distrib]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c v ⟨a, ha⟩
          exact ⟨c * a, by simp [ha, Finset.mul_sum, mul_assoc]⟩ }
    have hNP : N ≤ P := hr P fun p => hy p
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro t ht
    have h1 : (∑ q : Fin g, (matKO (ψ (t q))).comp
          (LinearMap.proj q : (Fin g → KOG O d) →ₗ[O] KOG O d)) (π y) =
        (stdG O (FractionRing O) d).mkQ
          (∑ q, ((ψ (t q)).map (algebraMap O (FractionRing O))).mulVec fun b => y (q, b)) := by
      rw [LinearMap.sum_apply, map_sum]
      rfl
    rw [h1, Submodule.mkQ_apply, mk_eq_zero_iff]
    intro a
    obtain ⟨c, hc⟩ := hNP (hrow t ht a)
    refine ⟨c, ?_⟩
    rw [hc, Fintype.sum_prod_type, Finset.sum_apply]
    rfl
end GlobalTheory.DetGen
