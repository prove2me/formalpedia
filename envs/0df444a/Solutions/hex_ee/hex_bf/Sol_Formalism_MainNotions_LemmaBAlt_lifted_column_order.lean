-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.lifted_column_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:56:46.539214+00:00
-- url     : https://prove2.me/submissions/57e6eee9-3bd4-4c25-863c-33a2a8a44112

import Definitions.hex_14.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_SelfDualLatticesOneOrbit
import Definitions.hex_e2.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnOrder
import Theorems.hex_45.hex_a7.Thm_Formalism_MainNotions_LemmaBAlt_lift_substitution_column_kernel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a7.hex_0e.Thm_Formalism_MainNotions_LemmaBAlt_Ord_main
import Theorems.hex_0d.hex_88.Thm_Formalism_MainNotions_LemmaBAlt_oS_top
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p f) O] {N r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (hF : FrobCong p f) (S : UniformizedDVR p O) (hsq : S.SqP) (LL : LiftLetters (Fin N))
    (g g' : Matrix (Fin (r + K)) (Fin (r + K)) (WF p f)) (hg : IsGLW g) (hg' : IsGLW g') (z : ℤ)
    (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (H : ColOK LL mu c) (hmono : Monotone LL.pos)
    (hz : ∀ i, LL.pos i ≤ z)
    (hposc : ∀ i j : Fin N, i < j → IsUsed mu c i → IsCostly mu c j → LL.pos i < LL.pos j)
    (J : Finset (Fin (r + K))) :
    InWjRg p f O S.w r LL g' (KKc p f (O := O) LL g z mu c J) (oc (fun i => p ^ (z - LL.pos i).toNat) mu c) := by
  have a1 : (g⁻¹ * g') * (g'⁻¹ * g) = 1 := by
    rw [mul_assoc, ← mul_assoc g', Matrix.mul_nonsing_inv g' hg', one_mul, Matrix.nonsing_inv_mul g hg]
  have a2 : (g'⁻¹ * g) * (g⁻¹ * g') = 1 := by
    rw [mul_assoc, ← mul_assoc g, Matrix.mul_nonsing_inv g hg, one_mul, Matrix.nonsing_inv_mul g' hg']
  have vecZ : ∀ i, LL.vec i = true → Matrix.vecMul (zetaL p f S.w LL g g' i)
      ((g⁻¹ * g').map (phiS p f O N r K (LL.pos i))) = yO S.w LL i := by
    intro i hv
    unfold zetaL; rw [if_pos hv, Matrix.vecMul_vecMul, map_inv_one _ _ _ a2, Matrix.vecMul_one]
  have covZ : ∀ i, LL.vec i = false → Matrix.mulVec ((g'⁻¹ * g).map (phiS p f O N r K (LL.pos i)))
      (zetaL p f S.w LL g g' i) = yO S.w LL i := by
    intro i hv
    unfold zetaL; rw [if_neg (by simp [hv]), Matrix.mulVec_mulVec, map_inv_one _ _ _ a2, Matrix.one_mulVec]
  have hts : Nonempty (TS p (C S.w : MvPolynomial (Fin N × Fin (r + K)) O) c mu LL.pos (zetaL p f S.w LL g g')
      (yO S.w LL)) := by
    by_cases hc : 1 ≤ c
    · refine ⟨mkTS hF S hsq c mu LL.pos _ _ (g⁻¹ * g') (g'⁻¹ * g) a1 a2 (fun j h hw => ?_) (fun j h hw => ?_)⟩
      · rcases hw with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact vecZ _ (H.rise j h h1).1
        · exact absurd hc h2
      · rcases hw with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact absurd hc h2
        · exact covZ _ (H.fall j h h1).1
    · refine ⟨mkTS hF S hsq c mu LL.pos _ _ (g'⁻¹ * g).transpose (g⁻¹ * g').transpose
        (by rw [← Matrix.transpose_mul, a1, Matrix.transpose_one])
        (by rw [← Matrix.transpose_mul, a2, Matrix.transpose_one]) (fun j h hw => ?_) (fun j h hw => ?_)⟩
      · rcases hw with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact absurd h2 hc
        · rw [Matrix.transpose_map, Matrix.vecMul_transpose]; exact covZ _ (H.fall j h h1).1
      · rcases hw with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [Matrix.transpose_map, Matrix.mulVec_transpose]; exact vecZ _ (H.rise j h h1).1
        · exact absurd h2 hc
  obtain ⟨ts⟩ := hts
  have hmain := fun J => (Ord_main p (Fact.out : p.Prime).ne_zero S.w LL mu c H hmono hposc _ ts N le_rfl z
    (fun i _ _ => hz i) J).1
  obtain ⟨q, hq⟩ := ts.inv z _ _ hmain J
  rw [oS_top] at hq
  unfold InWjRg
  rw [lift_substitution_column_kernel p f S.w LL g g' hg hg', hq]
  intro m
  exact ⟨q.coeff m, by rw [coeff_map, ← C_pow, coeff_C_mul]⟩
end Formalism.MainNotions.LemmaBAlt
