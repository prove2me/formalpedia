-- Prove2me | solution 1 for GlobalTheory.SkewBasis.exists_re_orthonormal_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:44:17.546387+00:00
-- url     : https://prove2.me/submissions/f67a9da6-6617-40e2-b137-ecd3ba8e62c7

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
import Definitions.hex_03.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewOrthonormalBasisAdaptedFiltration
import Theorems.hex_21.hex_91.Thm_GlobalTheory_SkewBasis_exists_orthonormal_adapted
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.SkewBasis
namespace GlobalTheory.SkewBasis
theorem _root_.solution {n d m : ℕ} (P : ℕ → Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (deg : Fin d → ℕ) (hP : ∀ c, P (c + 1) ≤ P c) (hm : P m = ⊥)
    (hd : ∀ c, Module.finrank ℝ (P c) =
      Module.finrank ℝ (P (c + 1)) + Fintype.card {i : Fin d // deg i = c}) :
    ∃ b : Fin d → Matrix (Fin n) (Fin n) ℂ,
      (∀ i k, ((b i * (b k)ᴴ).trace).re = if i = k then 1 else 0) ∧
      ∀ c, P c = Submodule.span ℝ (b '' {i | c ≤ deg i}) := by
  classical

  let e : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℝ] PiLp 2 (fun _ : Fin n × Fin n => ℂ) :=
    ((Matrix.ofLinearEquiv ℝ).symm.trans (LinearEquiv.curry ℝ ℂ (Fin n) (Fin n)).symm).trans
      (WithLp.linearEquiv 2 ℝ (Fin n × Fin n → ℂ)).symm
  have hev : ∀ (Z : Matrix (Fin n) (Fin n) ℂ) (p : Fin n × Fin n), (e Z) p = Z p.1 p.2 :=
    fun Z p => rfl
  have hinner : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, inner ℝ (e X) (e Y) = ((X * Yᴴ).trace).re := by
    intro X Y
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [hev, Complex.inner, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ → Submodule ℝ (PiLp 2 (fun _ : Fin n × Fin n => ℂ)),
      ∀ c, Q c = (P c).map (e : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] PiLp 2 (fun _ : Fin n × Fin n => ℂ)) :=
    ⟨_, fun c => rfl⟩
  have hQ1 : ∀ c, Q (c + 1) ≤ Q c := fun c => by
    rw [hQdef, hQdef]
    exact Submodule.map_mono (hP c)
  have hQ2 : Q m = ⊥ := by rw [hQdef, hm, Submodule.map_bot]
  have hQ3 : ∀ c, Module.finrank ℝ (Q c) =
      Module.finrank ℝ (Q (c + 1)) + Fintype.card {i : Fin d // deg i = c} := fun c => by
    rw [hQdef, hQdef, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]
    exact hd c
  obtain ⟨b', hb'o, hb's⟩ := exists_orthonormal_adapted Q deg hQ1 hQ2 hQ3
  refine ⟨fun i => e.symm (b' i), ?_, ?_⟩
  · intro i k
    rw [← hinner, e.apply_symm_apply, e.apply_symm_apply]
    exact hb'o i k
  · intro c
    have h1 := hb's c
    rw [hQdef] at h1
    have h2 := congrArg
      (Submodule.map (e.symm : PiLp 2 (fun _ : Fin n × Fin n => ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)) h1
    rw [Submodule.map_span, ← Set.image_comp] at h2
    have h3 : Submodule.map (e.symm : PiLp 2 (fun _ : Fin n × Fin n => ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
        (Submodule.map (e : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] PiLp 2 (fun _ : Fin n × Fin n => ℂ)) (P c)) =
        P c := by
      ext X
      simp
    rw [h3] at h2
    exact h2
end GlobalTheory.SkewBasis
