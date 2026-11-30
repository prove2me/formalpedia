-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_HW_torep_d__of_wt_13ffbb72f16d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:14:05.758437+00:00
-- url     : https://prove2.me/submissions/0b3d6ba9-0f38-4c6a-a880-f275f19e18ee

import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Theorems.hex_58.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torepSig_of_mem
import Theorems.hex_c9.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torep_inK_diag
import Theorems.hex_a1.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torep_exp_diag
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
open Matrix
namespace ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
private lemma diag_mem_lemma_3 {ε : Fin n → Bool} (f : Fin n → ℂ) (hf : ∀ b, f b * star (f b) = 1) :
    Matrix.diagonal f ∈ Kset ε := by
  unfold Kset
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext b
    exact hf b
  · simp only [Jm, Matrix.diagonal_mul_diagonal]
    congr 1
    funext b
    ring
private lemma expI_lemma_4 (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) * star (Complex.exp ((x : ℂ) * Complex.I)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
    show (x : ℂ) * Complex.I + (x : ℂ) * -Complex.I = 0 by ring, Complex.exp_zero]
end ReciprocityTheory.ChartRestriction.DS.HW
end
end

set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) {μ : Fin n → ℝ} {v : T.V}
    (hv : Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) (torepSig T) μ v) (a : Fin n) :
    T.dτ (Matrix.single a a 1) v = ((μ a : ℝ) : ℂ) • v := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : Fin n → ℂ, d = fun b => if b = a then Complex.I else 0 := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → Fin n → ℝ, θ = fun t b => if b = a then t else 0 := ⟨_, rfl⟩
  have hmem : ∀ t : ℝ, Matrix.diagonal (fun b => Complex.exp ((θ t b : ℂ) * Complex.I)) ∈ Kset ε :=
    fun t => diag_mem_lemma_3 _ fun b => expI_lemma_4 (θ t b)
  have hexp : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • Matrix.diagonal d) =
      Matrix.diagonal (fun b => Complex.exp ((θ t b : ℂ) * Complex.I)) := by
    intro t
    have h1 : (t : ℂ) • Matrix.diagonal d = Matrix.diagonal (fun b => ((θ t b : ℂ) * Complex.I)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hia : i = a
        · simp [hd, hθ, hia]
        · simp [hd, hθ, hia]
      · rw [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, smul_zero]
    rw [h1, torep_exp_diag]
  have hX : inK ε (Matrix.diagonal d) :=
    torep_inK_diag ε d (fun b => by by_cases hb : b = a <;> simp [hd, hb])
  have hXs : Matrix.diagonal d = Complex.I • Matrix.single a a (1 : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hia : i = a
      · simp [hd, hia, Matrix.single_apply]
      · simp [hd, hia, Matrix.single_apply, Ne.symm hia]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, Matrix.single_apply,
        if_neg (fun h' => hij (h'.1.symm.trans h'.2)), smul_zero]
  let γ : ℝ → KG ε := fun t => torepK ε (hmem t)
  have hγ : ∀ t : ℝ, toMK (γ t) = NormedSpace.exp ((t : ℂ) • Matrix.diagonal d) := fun t => by
    rw [hexp t]
    rfl
  have hF := T.hasDeriv _ hX γ hγ
  have hF' := ((ContinuousLinearMap.apply ℂ T.V v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hF
  have hval : ∀ t : ℝ, ((ContinuousLinearMap.apply ℂ T.V v).restrictScalars ℝ ∘
      fun t => ((T.τ (γ t) : unitary (T.V →L[ℂ] T.V)) : T.V →L[ℂ] T.V)) t =
      Complex.exp ((t : ℂ) * ((μ a : ℂ) * Complex.I)) • v := by
    intro t
    have h1 := hv (θ t) (hmem t)
    rw [torepSig_of_mem T (hmem t)] at h1
    have h2 : (∑ b, μ b * θ t b : ℝ) = μ a * t := by simp [hθ]
    rw [h2] at h1
    rw [show ((t : ℂ) * ((μ a : ℂ) * Complex.I)) = ((μ a * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact h1
  have hderiv : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * ((μ a : ℂ) * Complex.I)) • v)
      (((μ a : ℂ) * Complex.I) • v) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * ((μ a : ℂ) * Complex.I)))
        ((μ a : ℂ) * Complex.I) 0 := by
      have h4 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const ((μ a : ℂ) * Complex.I)).cexp
      simpa using h4
    exact h3.smul_const v
  have hF'' := hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall hval)
  have heq := hF'.unique hF''
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.apply_apply] at heq
  rw [hXs, map_smul, ContinuousLinearMap.smul_apply, mul_comm, ← smul_smul] at heq
  exact smul_right_injective T.V Complex.I_ne_zero heq
end ReciprocityTheory.ChartRestriction.DS.HW
