-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_main_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:31:25.608726+00:00
-- url     : https://prove2.me/submissions/af41e95e-5cce-4003-a305-b258ab80a514

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_a6.hex_ec.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_del_pos
import Theorems.hex_e7.hex_13.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_chain
import Theorems.hex_e5.hex_48.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_genIdx_dual
import Theorems.hex_e8.hex_a3.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_norm_prod
import Theorems.hex_b4.hex_cb.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_matEquiv_coe
import Theorems.hex_fc.hex_91.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_orth_nondeg
import Theorems.hex_78.hex_6b.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_incl
import Theorems.hex_6b.hex_04.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_norm_ne
import Theorems.hex_ba.hex_23.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_factor
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hS : StarConj E) {u w : Fin e → S.V}
    (hou : ∀ i j, i ≠ j → S.hT (u i) (u j) = 0) (how : ∀ i j, i ≠ j → S.hT (w i) (w j) = 0)
    (hpu : ∀ (τ : E →+* ℂ) i, 0 < nrm S τ (u i)) (hpw : ∀ (τ : E →+* ℂ) i, 0 < nrm S τ (w i))
    {L₁ L₂ : Submodule (𝓞 E) S.V} (hL₁ : L₁.FG) (hL₂ : L₂.FG)
    (hs₁ : spanE S L₁ = Submodule.span E (Set.range u)) (hs₂ : spanE S L₂ = Submodule.span E (Set.range w))
    (B : Matrix (Fin e) (Fin e) E) (hB : B.det ≠ 0) (g : ℕ) (hg : 0 < g)
    (hint : ∀ x y : Fin e → E, j_iota u x ∈ L₁ → j_iota w y ∈ L₂ →
      ∃ o : 𝓞 E, ∑ i, star (x i) * ∑ j, B i j * y j = (g : E) * (o : E))
    (hbd : ∀ (τ : E →+* ℂ) (x : Fin e → E) (j : Fin e), ‖τ (∑ i, star (x i) * B i j)‖ ≤
      2 * Real.sqrt (∑ i, ‖τ (x i)‖ ^ 2 * nrm S τ (u i)) * Real.sqrt (nrm S τ (w j))) :
    (g : ℝ) ^ (e * finrank ℚ E) ≤ 2 ^ (e * finrank ℚ E) * latDet S L₁ * latDet S L₂ := by
  have ha := j_norm_ne hS hpu
  have hc := j_norm_ne hS hpw
  have hlu : LinearIndependent E u :=
    LinearMap.linearIndependent_of_isOrthoᵢ (B := S.hT) (LinearMap.isOrthoᵢ_def.2 hou) ha
  have hlw : LinearIndependent E w :=
    LinearMap.linearIndependent_of_isOrthoᵢ (B := S.hT) (LinearMap.isOrthoᵢ_def.2 how) hc
  have hU₁ : spanE S L₁ ⊓ orth S (spanE S L₁) = ⊥ := by rw [hs₁]; exact j_orth_nondeg hou ha
  have hU₂ : spanE S L₂ ⊓ orth S (spanE S L₂) = ⊥ := by rw [hs₂]; exact j_orth_nondeg how hc
  obtain ⟨l1, d1, X1⟩ := j_genIdx_dual hlu hL₁ hs₁ hU₁
  obtain ⟨l2, d2, X2⟩ := j_genIdx_dual hlw hL₂ hs₂ hU₂
  have hdA : (Matrix.diagonal (fun i => (S.hT (u i) (u i))⁻¹) * B).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (ha i)) hB
  have hdA' : (Matrix.diagonal (fun i => (S.hT (w i) (w i))⁻¹) * B.conjTranspose).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_conjTranspose]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hc i)) (star_ne_zero.2 hB)
  have hint' : ∀ y x : Fin e → E, j_iota w y ∈ L₂ → j_iota u x ∈ L₁ →
      ∃ o : 𝓞 E, ∑ j, star (y j) * ∑ i, B.conjTranspose j i * x i = (g : E) * (o : E) := by
    intro y x hy hx
    obtain ⟨o, ho⟩ := hint x y hx hy
    obtain ⟨o', ho'⟩ := i_star_int o
    refine ⟨o', ?_⟩
    have key : ∑ j, star (y j) * ∑ i, B.conjTranspose j i * x i =
        star (∑ i, star (x i) * ∑ j, B i j * y j) := by
      simp only [star_sum, star_mul', star_star, Matrix.conjTranspose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [key, ho, star_mul', star_natCast]
    congr 1
    exact ho'.symm
  have hch := j_chain l1 l2 d1 d2 (j_matEquiv _ hdA) (j_matEquiv _ hdA') g hg
    (j_incl hou ha hs₁ B g hg hint hdA) (j_incl how hc hs₂ B.conjTranspose g hg hint' hdA')
  rw [j_matEquiv_coe, j_matEquiv_coe, LinearMap.det_toLin', LinearMap.det_toLin'] at hch
  have hchR : ((g : ℝ) ^ (e * finrank ℚ E)) ^ 2 ≤
      ((|Algebra.norm ℚ (Matrix.diagonal (fun i => (S.hT (u i) (u i))⁻¹) * B).det| : ℚ) : ℝ) *
        ((|Algebra.norm ℚ (Matrix.diagonal (fun i => (S.hT (w i) (w i))⁻¹) * B.conjTranspose).det| : ℚ) : ℝ) *
        (genIdx S (dualIn S L₁) L₁ * genIdx S (dualIn S L₂) L₂) := by
    rw [X1, X2]
    exact_mod_cast hch
  have hν : ((|Algebra.norm ℚ (Matrix.diagonal (fun i => (S.hT (u i) (u i))⁻¹) * B).det| : ℚ) : ℝ) *
      ((|Algebra.norm ℚ (Matrix.diagonal (fun i => (S.hT (w i) (w i))⁻¹) * B.conjTranspose).det| : ℚ) : ℝ) ≤
      4 ^ (e * finrank ℚ E) := by
    rw [j_norm_prod, j_norm_prod, ← Finset.prod_mul_distrib]
    calc _ ≤ ∏ _τ : E →+* ℂ, (4 : ℝ) ^ e :=
          Finset.prod_le_prod (fun τ _ => by positivity) (fun τ _ => j_factor hS hpu hpw B hbd τ)
      _ = 4 ^ (e * finrank ℚ E) := by
          rw [Finset.prod_const, Finset.card_univ, NumberField.Embeddings.card E ℂ, ← pow_mul]
  have permutedRowProductSplitSum : 0 ≤ genIdx S (dualIn S L₁) L₁ := by
    rw [X1]; exact div_nonneg (by exact_mod_cast (j_del_pos l1).le) (by exact_mod_cast (j_del_pos d1).le)
  have permutedRowProductSplit : 0 ≤ genIdx S (dualIn S L₂) L₂ := by
    rw [X2]; exact div_nonneg (by exact_mod_cast (j_del_pos l2).le) (by exact_mod_cast (j_del_pos d2).le)
  have h2 : ((g : ℝ) ^ (e * finrank ℚ E)) ^ 2 ≤
      4 ^ (e * finrank ℚ E) * (genIdx S (dualIn S L₁) L₁ * genIdx S (dualIn S L₂) L₂) :=
    hchR.trans (mul_le_mul_of_nonneg_right hν (mul_nonneg permutedRowProductSplitSum permutedRowProductSplit))
  have h3 := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul permutedRowProductSplitSum] at h3
  have h4 : Real.sqrt ((4 : ℝ) ^ (e * finrank ℚ E)) = 2 ^ (e * finrank ℚ E) := by
    have : ∀ N : ℕ, (4 : ℝ) ^ N = (2 ^ N) ^ 2 := fun N => by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this, Real.sqrt_sq (by positivity)]
  rw [h4, ← mul_assoc] at h3
  exact h3
end Formalism.MainNotions.LatticeGluingRadicals
