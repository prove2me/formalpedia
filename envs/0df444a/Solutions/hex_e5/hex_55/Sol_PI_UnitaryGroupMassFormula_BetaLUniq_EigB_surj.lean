-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.EigB.surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:11:14.436528+00:00
-- url     : https://prove2.me/submissions/489718b1-87e8-4524-903e-59cb1e89862f

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Theorems.hex_b2.hex_3e.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_smulO
import Theorems.hex_6b.hex_34.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_hT_smul_right
import Theorems.hex_df.hex_47.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_algebraMap_injO
import Theorems.hex_30.hex_ea.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_iv_spec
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq PI.UnitaryGroupMassFormula.BetaLUniq.EigB
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}
namespace PI.UnitaryGroupMassFormula.BetaLUniq.EigB
theorem _root_.solution {r : ℕ} (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (P : HeightOneSpectrum (𝓞 E))
    (ε : Fin r → S.V) (hε : ∀ a, ε a ∈ Λ)
    (hnk : ∀ c : Fin r → 𝓞 E, (∀ l ∈ Λ, ∃ p ∈ P.asIdeal, algebraMap (𝓞 E) E p =
      ∑ a, algebraMap (𝓞 E) E (c a) * S.hT (ε a) l) → ∀ a, c a ∈ P.asIdeal) :
    ∃ t : 𝓞 E, t ∉ P.asIdeal ∧ ∀ u : Fin r → 𝓞 E, ∃ l ∈ Λ, ∀ a,
      S.hT (ε a) l = algebraMap (𝓞 E) E t * algebraMap (𝓞 E) E (u a) := by
  classical
  have hmax : P.asIdeal.IsMaximal := P.isMaximal
  let _ : Field (𝓞 E ⧸ P.asIdeal) := Ideal.Quotient.field _
  let mk := Ideal.Quotient.mk P.asIdeal
  have iv_add : ∀ a, ∀ x ∈ Λ, ∀ y ∈ Λ, iv (ε a) (x + y) = iv (ε a) x + iv (ε a) y := by
    intro a x hx y hy
    apply algebraMap_injO
    rw [map_add, iv_spec hU (hε a) hx, iv_spec hU (hε a) hy, iv_spec hU (hε a) (Λ.add_mem hx hy),
      map_add]
  have iv_smul : ∀ a, ∀ (o : 𝓞 E), ∀ x ∈ Λ, iv (ε a) (o • x) = o * iv (ε a) x := by
    intro a o x hx
    apply algebraMap_injO
    rw [map_mul, iv_spec hU (hε a) hx, iv_spec hU (hε a) (Λ.smul_mem o hx), smulO, hT_smul_right]
  have iv_zero : ∀ a, iv (ε a) 0 = 0 := by
    intro a
    apply algebraMap_injO
    rw [iv_spec hU (hε a) Λ.zero_mem, map_zero, map_zero]
  let ρ : S.V → Fin r → 𝓞 E ⧸ P.asIdeal := fun x a => mk (iv (ε a) x)
  let Wk : Submodule (𝓞 E ⧸ P.asIdeal) (Fin r → 𝓞 E ⧸ P.asIdeal) :=
    { carrier := {w | ∃ x ∈ Λ, ρ x = w}
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        refine ⟨x + y, Λ.add_mem hx hy, ?_⟩
        funext a; simp only [ρ, Pi.add_apply, iv_add a x hx y hy, map_add]
      zero_mem' := ⟨0, Λ.zero_mem, by funext a; simp [ρ, iv_zero]⟩
      smul_mem' := by
        rintro q _ ⟨x, hx, rfl⟩
        obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective q
        refine ⟨o • x, Λ.smul_mem o hx, ?_⟩
        funext a; simp only [ρ, Pi.smul_apply, iv_smul a o x hx, map_mul, smul_eq_mul]; rfl }
  have hW : Wk = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne)
      inferInstance
    let ef : Fin r → (Fin r → 𝓞 E ⧸ P.asIdeal) := fun a j => if a = j then 1 else 0
    have hc : ∀ a, ∃ c : 𝓞 E, mk c = f (ef a) := fun a => Ideal.Quotient.mk_surjective _
    choose c hc using hc
    have hfw : ∀ w, f w = ∑ a, w a * f (ef a) := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      simp [ef, smul_eq_mul]
    have hall := hnk c (by
      intro l hl
      refine ⟨∑ a, c a * iv (ε a) l, ?_, ?_⟩
      · rw [← Ideal.Quotient.eq_zero_iff_mem]
        have h1 : f (ρ l) = 0 := by
          have : f (ρ l) ∈ Wk.map f := Submodule.mem_map_of_mem ⟨l, hl, rfl⟩
          rw [hfW] at this
          exact (Submodule.mem_bot _).mp this
        rw [hfw] at h1
        rw [map_sum]
        simp only [map_mul]
        rw [← h1]
        apply Finset.sum_congr rfl
        intro a _
        show mk (c a) * mk (iv (ε a) l) = mk (iv (ε a) l) * f (ef a)
        rw [hc a]; ring
      · rw [map_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [map_mul, iv_spec hU (hε a) hl])
    apply hf0
    apply LinearMap.ext
    intro w
    rw [hfw]
    simp only [LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro a _
    rw [← hc a, Ideal.Quotient.eq_zero_iff_mem.mpr (hall a), mul_zero]
  have hlam : ∀ a, ∃ x ∈ Λ, ρ x = fun j => if a = j then 1 else 0 := by
    intro a
    have : (fun j => if a = j then (1 : 𝓞 E ⧸ P.asIdeal) else 0) ∈ Wk := by rw [hW]; trivial
    exact this
  choose lam hlamΛ hlamρ using hlam
  let Mo : Matrix (Fin r) (Fin r) (𝓞 E) := fun b a => iv (ε b) (lam a)
  have hMo : Mo.map mk = 1 := by
    ext b a
    have h := congrFun (hlamρ a) b
    simp only [ρ] at h
    show mk (iv (ε b) (lam a)) = (1 : Matrix (Fin r) (Fin r) _) b a
    rw [h, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  have hdet : mk Mo.det = 1 := by
    rw [RingHom.map_det]
    change (Mo.map mk).det = 1
    rw [hMo, Matrix.det_one]
  refine ⟨Mo.det, ?_, ?_⟩
  · intro hmem
    have : mk Mo.det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [hdet] at this
    exact one_ne_zero this
  · intro u
    let wv := Mo.adjugate.mulVec u
    refine ⟨∑ a, wv a • lam a, Submodule.sum_mem _ (fun a _ => Λ.smul_mem _ (hlamΛ a)), ?_⟩
    intro b
    have hmv : (Mo.mulVec wv) b = Mo.det * u b := by
      simp only [wv, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    have e1 : S.hT (ε b) (∑ a, wv a • lam a) = algebraMap (𝓞 E) E ((Mo.mulVec wv) b) := by
      rw [map_sum]
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [smulO, hT_smul_right, ← iv_spec hU (hε b) (hlamΛ a)]
      simp only [Mo]; ring
    rw [e1, hmv, map_mul]
end PI.UnitaryGroupMassFormula.BetaLUniq.EigB
