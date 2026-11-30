-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsRedKerA.stepA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:59:48.568887+00:00
-- url     : https://prove2.me/submissions/4983e628-7950-4418-aa86-8204a440464c

import Mathlib
import Definitions.hex_1c.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RedBasicsPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_c5.hex_db.Thm_Formalism_L2_SG_Pf_RedBasicsPf_smul_mem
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
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsRedKerA
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst)
namespace Formalism.L2.SG.Pf.AllRowsRedKerA
theorem _root_.solution {w : HeightOneSpectrum (𝓞 I.E)} {p : ℕ} (hp : p.Prime) (hcard : Nat.card (𝓞 I.E ⧸ w.asIdeal) = p)
    {m : ℕ} {x : I.Gf} (hx : x ∈ I.Kset) (hR : RedMat0 I w p x (1 : Matrix (Fin m) (Fin m) (ZMod p))) :
    ∀ y ∈ I.Lf, (I.fmat x - 1) *ᵥ y ∈ Lq I w := by
  haveI : Fact (1 < p) := ⟨hp.one_lt⟩
  have H0 : ∀ m ∈ wLat0 I w, (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (m i)) ∈ Lq I w := by
    intro m hm
    show _ ∈ Submodule.span _ _
    exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
  have G0 : ∀ l ∈ I.L, (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (l i)) ∈ I.Lf := by
    intro l hl
    show _ ∈ Submodule.span _ _
    exact Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩
  have hstab : ∀ z, z ∈ I.Lf ↔ I.fmat x *ᵥ z ∈ I.Lf := hx
  have hint : ∀ a : 𝓞 I.E, Formalism.UG.inclE (F := I.F) (Af I.F) (a : I.E) ∈ IntAf I.F I.E := fun a => by
    show _ ∈ Subring.closure _
    exact Subring.subset_closure (Or.inl ⟨⟨(a : I.E), a, rfl⟩, rfl⟩)
  have H1 : ∀ a ∈ w.asIdeal, ∀ z ∈ I.Lf, Formalism.UG.inclE (F := I.F) (Af I.F) (a : I.E) • z ∈ Lq I w := by
    intro a ha z hz
    unfold AutInst.Lf lamAf at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨l, hl⟩, rfl⟩ := hz
      show Formalism.UG.inclE (F := I.F) (Af I.F) (a : I.E) • (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (l i)) ∈ Lq I w
      have e : Formalism.UG.inclE (F := I.F) (Af I.F) (a : I.E) • (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (l i)) =
          fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (((a : I.E) • l) i) := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      rw [e]
      exact H0 _ (Submodule.subset_span ⟨a, ha, l, hl, rfl⟩)
    | zero => rw [smul_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [smul_add]; exact add_mem hu hv
    | smul r u _ hu =>
      rw [smul_comm]
      exact Submodule.smul_mem _ r hu
  have H2 : ∀ m ∈ wLat0 I w, I.fmat x *ᵥ (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (m i)) ∈ Lq I w := by
    intro m hm
    unfold wLat0 at hm
    induction hm using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, l, hl, rfl⟩ := hz
      have e : (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (((a : I.E) • l) i)) =
          Formalism.UG.inclE (F := I.F) (Af I.F) (a : I.E) • fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (l i) := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      rw [e, Matrix.mulVec_smul]
      exact H1 a ha _ ((hstab _).1 (G0 l hl))
    | zero =>
      have e : (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) ((0 : Fin I.n → I.E) i)) = 0 := by
        funext i
        simp
      rw [e, Matrix.mulVec_zero]
      exact zero_mem _
    | add u v _ _ hu hv =>
      have e : (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) ((u + v) i)) =
          (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (u i)) + fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (v i) := by
        funext i
        simp [map_add]
      rw [e, Matrix.mulVec_add]
      exact add_mem hu hv
    | smul o u _ hu =>
      have e : (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) ((o • u) i)) =
          Formalism.UG.inclE (F := I.F) (Af I.F) (o : I.E) • fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (u i) := by
        funext i
        rw [Pi.smul_apply, ← algebraMap_smul I.E o (u i), smul_eq_mul, map_mul]
        rfl
      rw [e, Matrix.mulVec_smul]
      exact Submodule.smul_mem _ (⟨Formalism.UG.inclE (F := I.F) (Af I.F) (o : I.E), hint o⟩ : IntAf I.F I.E) hu
  obtain ⟨b, ⟨hbL, hspan⟩, hb⟩ := hR
  have hbi : ∀ k, (I.fmat x - 1) *ᵥ (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (b k i)) ∈ Lq I w := by
    intro k
    have hk := hb k
    have hsum : (∑ j, ((((1 : Matrix (Fin m) (Fin m) (ZMod p)) j k).val : ℕ) : I.E ⊗[I.F] Af I.F) •
        (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (b j i))) = fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (b k i) := by
      rw [Finset.sum_eq_single k]
      · simp [ZMod.val_one]
      · intro j _ hjk
        simp [Matrix.one_apply_ne hjk]
      · intro h
        exact absurd (Finset.mem_univ k) h
    rw [hsum] at hk
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact hk
  intro y hy
  unfold AutInst.Lf lamAf at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨l, hl⟩, rfl⟩ := hz
    obtain ⟨c, hc⟩ := hspan l hl
    show (I.fmat x - 1) *ᵥ (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (l i)) ∈ Lq I w
    have hdec : (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (l i)) =
        (∑ k, ((c k : ℤ) : I.E ⊗[I.F] Af I.F) • (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (b k i))) +
          (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) ((l - ∑ k, (c k : I.E) • b k) i)) := by
      funext i
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, map_sub, map_sum,
        map_mul, map_intCast]
      ring
    rw [hdec, Matrix.mulVec_add, Matrix.mulVec_sum]
    refine add_mem (Submodule.sum_mem _ fun k _ => ?_) ?_
    · rw [Matrix.mulVec_smul]
      exact Submodule.smul_mem _ (⟨((c k : ℤ) : I.E ⊗[I.F] Af I.F), intCast_mem _ (c k)⟩ : IntAf I.F I.E) (hbi k)
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      exact sub_mem (H2 _ hc) (H0 _ hc)
  | zero => rw [Matrix.mulVec_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [Matrix.mulVec_add]; exact add_mem hu hv
  | smul r u _ hu =>
    show (I.fmat x - 1) *ᵥ ((r : I.E ⊗[I.F] Af I.F) • u) ∈ _
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ r hu
end Formalism.L2.SG.Pf.AllRowsRedKerA
