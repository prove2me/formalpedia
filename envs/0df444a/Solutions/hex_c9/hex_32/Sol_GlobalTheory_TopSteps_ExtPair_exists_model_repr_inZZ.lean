-- Prove2me | solution 1 for GlobalTheory.TopSteps.ExtPair.exists_model_repr_inZZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:27:25.150899+00:00
-- url     : https://prove2.me/submissions/aec54958-1785-43e5-997f-2b4f4b43281c

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_1f.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedPhiGammaModelCharacterEqStandardStatement
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbcStatement
import Definitions.hex_a8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPreimageOfInjectiveFinDimRepModelHomStatement
import Definitions.hex_64.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPushOfSurjective
import Definitions.hex_21.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapExactMiddle
import Definitions.hex_f6.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapAevalNab
import Definitions.hex_63.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPhiGammaModelExtensionCocyclePair
import Theorems.hex_2a.hex_42.Thm_GlobalTheory_TopSteps_ExtPair_exists_proj
import Theorems.hex_7c.hex_ba.Thm_GlobalTheory_TopSteps_ExtPair_mem_sh_comap
import Theorems.hex_1a.hex_e2.Thm_GlobalTheory_TopSteps_ExtPair_aeval_nab_mem
import Theorems.hex_44.hex_c1.Thm_GlobalTheory_TopSteps_ExtPair_aeval_nab_fixed
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_85.hex_74.Thm_GlobalTheory_JHMatch_HasFactors_zero
import Theorems.hex_f6.hex_29.Thm_GlobalTheory_Models_DFun_map_exact_middle
import Theorems.hex_9a.hex_27.Thm_GlobalTheory_Models_EPolyModel_map
import Theorems.hex_23.hex_00.Thm_GlobalTheory_Models_EPolyModel_map_aeval_nab
import Theorems.hex_6b.hex_66.Thm_GlobalTheory_Models_EPolyModel_model_ePoly
import Theorems.hex_09.hex_14.Thm_GlobalTheory_Models_ModTh_model_push_of_surjective
import Theorems.hex_b9.hex_51.Thm_GlobalTheory_PhiGam_mem_sh_iff_exists
import Theorems.hex_d5.hex_8a.Thm_GlobalTheory_PhiGam_mem_sh_iff_smul_mem
import Theorems.hex_27.hex_06.Thm_GlobalTheory_PhiGam_sh_le_sh_of_le
import Theorems.hex_8c.hex_ab.Thm_GlobalTheory_PhiGam_sh_sh_eq
import Theorems.hex_2e.hex_37.Thm_GlobalTheory_PhiGam_sh_zero_eq
import Theorems.hex_f8.hex_b5.Thm_GlobalTheory_T_model_preimage_of_injective_finDimRepModelHom
import Theorems.hex_0c.hex_be.Thm_GlobalTheory_T_obj_and_abc_of_model
import Theorems.hex_3c.hex_ae.Thm_GlobalTheory_T_twistedPhiGammaModel_character_eq_standard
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
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.ExtPair
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
namespace GlobalTheory.TopSteps.ExtPair
theorem _root_.solution : ∀ {k G : Type} [Field k] [Group G] {l n : ℕ} [Fact l.Prime] [CharP k l] [NeZero n]
    {R : RingPG k l} (F : DFun R n G) {r : ℕ} {Dt : TopData n r} (M : ModTh F Dt), Dt.T1 l → Dt.T2 l → Dt.T3 l →
    ∀ (A : Ob k G) (z : G → Fin A.m → k), z ∈ M.twistedModelAdmissibleCocycles A →
      ∃ (N : Lats k n A.m) (b g : ZMod n → Vc k A.m), M.Model A N ∧ Repr F A z b g ∧ InZZ (F.D A) Dt N b g := by
  intro k G _ _ l n _ _ _ R F r Dt M h1 h2 h3 A z hz
  obtain ⟨E, NE, ⟨hm, a, e, ha, hai, he, hez⟩, hNE⟩ := hz
  obtain ⟨p, hex, hpe, hps⟩ := exists_proj hm a e hai he
  have hpa : ∀ y, p (a y) = 0 := hex.apply_apply_eq_zero
  have hp : IsHom E (chr 1) p := by
    intro σ x
    obtain ⟨y, hy⟩ := (hex (x - p x 0 • e)).1 (by
      rw [map_sub, map_smul, hpe]; funext j; rw [Subsingleton.elim j 0]; simp)
    have hx : x = a y + p x 0 • e := by rw [hy]; abel
    have h : p (E.ρ σ x) = p x := by
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      rw [map_add, map_smul, ← ha, hez]
      simp only [map_add, map_smul, hpa, add_zero]
    rw [h]
    change _ = (((1 : G →* kˣ) σ : kˣ) : k) • p x
    simp
  obtain ⟨oE, -, hAB, hC⟩ := GlobalTheory.T.obj_and_abc_of_model F M E NE hNE
  have oA := F.obj_sub A E a ha hai oE
  have o1 := F.obj_one
  have hq : M.Model (chr 1) (F.push E (chr 1) p NE) :=
    GlobalTheory.Models.ModTh.model_push_of_surjective F M E (chr 1) p NE hp hps hNE
  have hq' : ∀ χ : G →* kˣ, χ = 1 → M.Model (chr χ) (F.push E (chr 1) p NE) := by
    rintro _ rfl; exact hq
  have hpush : ∀ i, F.push E (chr 1) p NE i = Submodule.span k⟦X⟧ {F.unit i} := fun i => by
    rw [← M.χ_zero i]
    exact congrFun (GlobalTheory.T.twistedPhiGammaModel_character_eq_standard F M h1 h2 h3 0 le_rfl (by exact_mod_cast Dt.one_le_letterBlockLength) _
      (hq' _ (by simp))) i
  have hε : ∀ i, ∃ ε ∈ NE i, F.map E (chr 1) p i ε = F.unit i := fun i => by
    have : F.unit i ∈ F.push E (chr 1) p NE i := by
      rw [hpush]; exact Submodule.mem_span_singleton_self _
    exact this
  choose ε hεN hεp using hε
  have hD := GlobalTheory.Models.DFun.map_exact_middle F A E (chr 1) a p oE ha hp hai hps hex
  have hinj := F.map_inj A E a oA oE ha hai
  have aφ := F.map_φ A E a oA oE ha
  have aγ := F.map_γ A E a oA oE ha
  have pφ := F.map_φ E (chr 1) p oE o1 hp
  have pγ := F.map_γ E (chr 1) p oE o1 hp
  have hb : ∀ i, ∃ b, F.map A E a i b = (F.D E).φ i (ε (i - 1)) - ε i := fun i =>
    (hD i _).1 (by rw [map_sub, pφ, hεp, hεp, F.unit_φ, sub_self])
  have hg : ∀ i, ∃ g, F.map A E a i g = (F.D E).γ i (ε i) - ε i := fun i =>
    (hD i _).1 (by rw [map_sub, pγ, hεp, F.unit_γ, sub_self])
  choose b hb using hb
  choose g hg using hg
  refine ⟨F.pre A E a NE, b, g, GlobalTheory.T.model_preimage_of_injective_finDimRepModelHom F M A E a NE ha hai hNE,
    ⟨E, a, p, e, ε, oE, ha, hp, hai, hex, hpe, hez, fun i => ⟨hεp i, hb i, hg i⟩⟩, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · apply hinj i
    rw [map_sub, map_sub, aφ, aγ, hb, hg, hg, map_sub, map_sub, (F.D E).comm]
    abel
  · refine (mem_sh_comap _ _ _ _).2 ?_
    rw [hg]; exact hC i _ (hεN i)
  · intro _
    refine (mem_sh_comap _ _ _ _).2 ?_
    rw [hb]
    have hw : 1 ≤ Dt.w i := (Dt.range i (Dt.w i) (Multiset.mem_add.2 (Or.inr (mem_block.2
      ⟨le_rfl, by have := Dt.one_le_letterBlockLength; omega⟩)))).1
    refine Submodule.sub_mem _ ((hAB i).1 (Submodule.subset_span ⟨_, hεN _, rfl⟩)) ?_
    apply sh_le_sh_of_le (a := 0) (by omega)
    rw [sh_zero_eq]; exact hεN i
  · intro hi
    constructor
    · have hdec : ∀ y ∈ pull ((F.D E).φ i) (NE (i - 1)), ∃ m ∈ pull ((F.D A).φ i) (F.pre A E a NE (i - 1)),
          ∃ c : k⸨X⸩, y = F.map A E a i m + c • (F.D E).φ i (ε (i - 1)) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨x, hx, rfl⟩ := hy
          have h4 : F.map E (chr 1) p (i - 1) x ∈ F.push E (chr 1) p NE (i - 1) := ⟨x, hx, rfl⟩
          rw [hpush, Submodule.mem_span_singleton] at h4
          obtain ⟨c, hc⟩ := h4
          obtain ⟨m, hm⟩ := (hD (i - 1) (x - c • ε (i - 1))).1 (by
            rw [map_sub, LinearMap.map_smul_of_tower, hεp, hc, sub_self])
          have hmN : m ∈ F.pre A E a NE (i - 1) := by
            change F.map A E a (i - 1) m ∈ NE (i - 1)
            rw [hm]; exact Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (hεN _))
          refine ⟨(F.D A).φ i m, Submodule.subset_span ⟨m, hmN, rfl⟩, R.φ (algebraMap k⟦X⟧ k⸨X⸩ c), ?_⟩
          rw [aφ, hm, ← (F.D E).φ_semi i, algebraMap_smul, ← map_add, sub_add_cancel]
        | zero => exact ⟨0, Submodule.zero_mem _, 0, by simp⟩
        | add y y' _ _ hy hy' =>
          obtain ⟨m, hm, c, rfl⟩ := hy
          obtain ⟨m', hm', c', rfl⟩ := hy'
          exact ⟨m + m', Submodule.add_mem _ hm hm', c + c', by rw [map_add, add_smul]; abel⟩
        | smul d y _ hy =>
          obtain ⟨m, hm, c, rfl⟩ := hy
          refine ⟨d • m, Submodule.smul_mem _ _ hm, d • c, ?_⟩
          rw [smul_add, LinearMap.map_smul_of_tower, smul_assoc]
      obtain ⟨m, hm, c, hc⟩ := hdec _ ((hAB i).2 (mem_sh_iff_exists.2 ⟨_, hεN i, rfl⟩))
      have h5 := congrArg (F.map E (chr 1) p i) hc
      rw [map_smul, map_add, map_smul, pφ, hεp, hεp, F.unit_φ, (hD i).apply_apply_eq_zero, zero_add] at h5
      have h6 : vv k ^ Dt.wst i = c := smul_left_injective _ (F.unit_ne i) h5
      rw [mem_sh_iff_smul_mem, neg_neg]
      have h7 : vv k ^ Dt.wst i • b i = -m := by
        apply hinj i
        rw [map_smul, hb, smul_sub, hc, h6, map_neg]; abel
      rw [h7]; exact Submodule.neg_mem _ hm
    · obtain ⟨f, hf, hfN⟩ := GlobalTheory.Models.EPolyModel.model_ePoly F M h1 h3 E NE hNE i hi
      obtain ⟨x, hx⟩ := (hD i (ε i - (f.eval 0)⁻¹ • Polynomial.aeval (nab ((F.D E).γ i)) f (ε i))).1 (by
        rw [map_sub, LinearMap.map_smul_of_tower,
          EPolyModel.map_aeval_nab (F.map E (chr 1) p i) _ _ (pγ i), hεp, aeval_nab_fixed _ _ _ (F.unit_γ i),
          smul_smul, inv_mul_cancel₀ hf, one_smul, sub_self])
      refine ⟨x, ?_, (mem_sh_comap _ _ _ _).2 ?_⟩
      · change F.map A E a i x ∈ NE i
        rw [hx]
        exact Submodule.sub_mem _ (hεN i)
          (Submodule.smul_of_tower_mem _ _ (aeval_nab_mem _ _ (hC i) f _ (hεN i)))
      · have h4 := hfN _ (hεN i)
        set y := Polynomial.aeval (nab ((F.D E).γ i)) f (ε i)
        have h5 : (F.D E).γ i y - y ∈ sh (Dt.wst i + 2) (NE i) := by
          rw [show Dt.wst i + 2 = 1 + (Dt.wst i + 1) by ring, ← sh_sh_eq, mem_sh_iff_smul_mem, zpow_neg_one]
          exact h4
        have h6 : F.map A E a i (g i - ((F.D A).γ i x - x)) = (f.eval 0)⁻¹ • ((F.D E).γ i y - y) := by
          rw [map_sub, map_sub, aγ, hg, hx, map_sub, map_smul, smul_sub]; abel
        rw [h6]
        exact Submodule.smul_of_tower_mem _ _ h5
end GlobalTheory.TopSteps.ExtPair
