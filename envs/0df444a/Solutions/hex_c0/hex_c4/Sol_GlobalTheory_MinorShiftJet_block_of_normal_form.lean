-- Prove2me | solution 1 for GlobalTheory.MinorShiftJet.block_of_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:05:00.744157+00:00
-- url     : https://prove2.me/submissions/01f4899c-78f8-4316-aafc-87b4131e3bf2

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BlockOfNormalForm
import Theorems.hex_ec.hex_86.Thm_GlobalTheory_MinorShiftJet_ge_det
import Theorems.hex_4e.hex_bf.Thm_GlobalTheory_MinorShiftJet_exists_int_inv
import Theorems.hex_3c.hex_ed.Thm_GlobalTheory_MinorShiftJet_IntCoeff_mul
import Theorems.hex_bb.hex_f9.Thm_GlobalTheory_MinorShiftJet_intCoeff_one
import Theorems.hex_4c.hex_46.Thm_GlobalTheory_MinorShiftJet_IntCoeff_pow
import Theorems.hex_de.hex_9d.Thm_GlobalTheory_MinorShiftJet_intCoeff_linear
import Theorems.hex_0b.hex_1e.Thm_GlobalTheory_MinorShiftJet_cc_linear
import Theorems.hex_20.hex_2c.Thm_GlobalTheory_MinorShiftJet_diagCoord_subst
import Theorems.hex_44.hex_f3.Thm_GlobalTheory_MinorShiftJet_exists_std_coords
import Theorems.hex_1f.hex_7e.Thm_GlobalTheory_MinorShiftJet_one_sub_ne
import Theorems.hex_ae.hex_9f.Thm_GlobalTheory_MinorShiftJet_toW_same
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_MinorShiftJet_toW_ne
import Theorems.hex_3c.hex_f6.Thm_GlobalTheory_MinorShiftJet_cc_rowForm
import Theorems.hex_3d.hex_af.Thm_GlobalTheory_MinorShiftJet_jetAt0_rowForm
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_MinorShiftJet_subst_rowCopy
import Theorems.hex_b8.hex_0f.Thm_GlobalTheory_MinorShiftJet_subst_upG
import Theorems.hex_56.hex_ec.Thm_GlobalTheory_MinorShiftJet_inRow_rowForm
import Theorems.hex_50.hex_4c.Thm_GlobalTheory_MinorShiftJet_restr_rows
import Theorems.hex_f6.hex_ea.Thm_GlobalTheory_MinorShiftJet_det_change
import Theorems.hex_17.hex_1e.Thm_GlobalTheory_MinorShiftJet_v_le_of_int_mul
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_58.hex_f3.Thm_GlobalTheory_MinorShiftJet_complete_rows
import Theorems.hex_e1.hex_9a.Thm_GlobalTheory_MinorShiftJet_constantCoeff_subst_same
import Theorems.hex_fb.hex_ce.Thm_GlobalTheory_MinorShiftJet_jetAt0_C_mul
import Theorems.hex_b0.hex_ac.Thm_GlobalTheory_MinorShiftJet_subst_mvExp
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
open scoped BigOperators
open Classical
open MvPowerSeries Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.MinorShiftJet
variable {K : Type} [Field K]
variable {I : Fin 2 → Type} [∀ g, Fintype (I g)]
variable {V : VF K} {d : ℕ} [NeZero d] {J : Fin 2 → Type} [∀ g, Fintype (J g)]
namespace GlobalTheory.MinorShiftJet
theorem _root_.solution (X : RowData K V d I J) (g : Fin 2) (a : ZMod d) (i : ℕ)
    (p : Fin X.n → I g) (p' : Fin X.n → I (1 - g)) (hp : Function.Injective p) (hp' : Function.Injective p')
    (n0 : ℕ) (e : Fin n0 → I g → K) (v' : Fin X.n → I (1 - g) → K) (Φ : Fin X.n → Fin n0 → K)
    (hM : X.MConcl g a i (fun b x => if x = p b then 1 else 0) (fun b x => if x = p' b then 1 else 0)
      n0 e v' Φ) (hn : n0 ≤ X.n) (h1 : MvPowerSeries (PVar n0) K)
    (hR : hRows n0 (X.hGood g a i hn e v') = hP K V.l i n0 h1) :
    ∃ (S : ∀ g, Sys (X.G g)) (t : ∀ g, I g → MvPowerSeries (I g) K), (∀ g, (S g).IsT (t g)) ∧
      ∃ hr tt tt' : Fin X.n → MvPowerSeries (PVar X.n) K, BiHyp V.l i n0 X.n hn hr tt tt' h1 ∧
        ∀ y : ℕ, ∃ gr : Fin X.n → MvPowerSeries (WV I) K, (∀ ρ, gr ρ ∈ IntGerm V t) ∧
          V.v (ValOf X.hL (letterDet K g p ^ (V.l ^ i * y) * letterDet K (1 - g) p' ^ y)
            (fun _ => some (g, a, a + (i : ZMod d))) gr) ≤
          V.v (jetAt0 (detL K X.n ^ (V.l ^ i * y) * detR K X.n ^ y) (BiF V.l i n0 X.n y hr tt tt')) := by
  obtain ⟨-, ⟨-, w, hw, hew⟩, ⟨A, hA, heA⟩, ⟨Y, hY, hYd, hv⟩, -⟩ := hM
  choose S t hSt hlow using fun g => exists_std_coords (X.G g)
  obtain ⟨Ab, Bb, hAb, hBb, hAB, hAA⟩ := complete_rows V A (fun b c => w (p b) c) hA (fun b c => hw _ _)
    (fun c c' => by
      rw [← hew c c']
      simp only [heA, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp) X.n hn le_rfl
  obtain ⟨Z, hZ, hYZ⟩ := exists_int_inv Y hY hYd
  set E : Fin X.n → I g → K := fun c x => ∑ b, Ab c b * if x = p b then 1 else 0 with hE
  have hEp : ∀ c b, E c (p b) = Ab c b := by
    intro c b
    simp [hE, hp.eq_iff]
  have hvp : ∀ c b, v' c (p' b) = Y c b := by
    intro c b
    simp [hv, hp'.eq_iff]
  have hEe : ∀ c, E (Fin.castLE hn c) = e c := by
    intro c; funext x
    rw [heA]; simp only [hE, hAA]
  have h0 : constantCoeff (X.hL g a (a + (i : ZMod d))) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact X.hL_axes _ _ _ 0 (Or.inl (by simp))
  refine ⟨S, t, hSt, fun ρ => subst (rowForm g E v' ρ) (X.hL g a (a + (i : ZMod d))),
    fun ρ => subst (fun x => ∑ c, E c x • (MvPowerSeries.X (Sum.inl (ρ, c)) : MvPowerSeries (PVar X.n) K))
      (∑ b, Bb b ρ • t g (p b)),
    fun ρ => subst (fun x => ∑ c, v' c x • (MvPowerSeries.X (Sum.inr (ρ, c)) : MvPowerSeries (PVar X.n) K))
      (∑ b, Z b ρ • t (1 - g) (p' b)), ⟨fun ρ => inRow_rowForm _ _ _ _ _, fun ρ => ?_, fun ρ _ => ?_,
      fun ρ _ => ?_, ?_⟩, fun y => ?_⟩
  · rw [constantCoeff_subst_same (cc_rowForm g E v' ρ), h0]
  · exact diagCoord_subst _ ρ _ (hlow g) E p _ fun c => by simp only [hEp, hAB]
  · exact diagCoord_subst _ ρ _ (hlow (1 - g)) v' p' _ fun c => by simp only [hvp, hYZ]
  · rw [restr_rows, ← hR]
    simp only [hEe]
    rfl
  · have hup : HasSubst (fun w : WV I => upG w.1 (t w.1 w.2)) :=
      hasSubst_of_constantCoeff_zero fun w => by
        unfold upG
        rw [constantCoeff_subst_same (fun x => by simp)]
        exact (hSt w.1).1 w.2
    let γ : Fin X.n → MvPowerSeries (WV I) K := fun ρ => if ρ.val < n0 then 1 else
      (∑ b, Bb b ρ • MvPowerSeries.X (⟨g, p b⟩ : WV I)) ^ (V.l ^ i * y) *
        (∑ b, Z b ρ • MvPowerSeries.X (⟨1 - g, p' b⟩ : WV I)) ^ y
    refine ⟨fun ρ => subst (fun w : WV I => upG w.1 (t w.1 w.2)) (γ ρ), fun ρ => ⟨γ ρ, ?_, rfl⟩, ?_⟩
    · change IntCoeff V (γ ρ)
      simp only [γ]
      split_ifs
      · exact intCoeff_one V
      · exact ((intCoeff_linear _ (fun b => hBb b ρ) _).pow _).mul ((intCoeff_linear _ (fun b => hZ b ρ) _).pow _)
    have hσ : ∀ z : Fin X.n × WV I, constantCoeff (rowForm g E v' z.1 z.2) = 0 := fun z => cc_rowForm _ _ _ _ _
    have hs := hasSubst_of_constantCoeff_zero hσ
    have hF : BiF V.l i n0 X.n y (fun ρ => subst (rowForm g E v' ρ) (X.hL g a (a + (i : ZMod d))))
        (fun ρ => subst (fun x => ∑ c, E c x •
          (MvPowerSeries.X (Sum.inl (ρ, c)) : MvPowerSeries (PVar X.n) K)) (∑ b, Bb b ρ • t g (p b)))
        (fun ρ => subst (fun x => ∑ c, v' c x •
          (MvPowerSeries.X (Sum.inr (ρ, c)) : MvPowerSeries (PVar X.n) K)) (∑ b, Z b ρ • t (1 - g) (p' b))) =
        subst (fun z : Fin X.n × WV I => rowForm g E v' z.1 z.2)
          (∏ ρ, (rowCopy ρ (subst (fun w : WV I => upG w.1 (t w.1 w.2)) (γ ρ)) *
            mvExp (rowCopy ρ (X.hL g a (a + (i : ZMod d)))))) := by
      rw [← coe_substAlgHom hs, map_prod]
      unfold BiF
      refine Finset.prod_congr rfl fun ρ _ => ?_
      have hρ := hasSubst_of_constantCoeff_zero (cc_rowForm g E v' ρ)
      rw [map_mul, coe_substAlgHom, subst_mvExp hσ _ (by
        unfold rowCopy
        rw [constantCoeff_subst_same (fun x => by simp), h0]), subst_rowCopy _ hσ, subst_rowCopy _ hσ]
      congr 1
      change _ = subst (rowForm g E v' ρ) _
      rw [← coe_substAlgHom hup, ← coe_substAlgHom hρ]
      simp only [γ]
      split_ifs
      · rw [map_one, map_one]
      · simp only [map_mul, map_pow, map_sum, map_smul, substAlgHom_X]
        simp only [coe_substAlgHom, subst_upG _ (cc_rowForm g E v' ρ)]
        have e1 : (fun x => rowForm g E v' ρ ⟨g, x⟩) = fun x => ∑ c, E c x •
            (MvPowerSeries.X (Sum.inl (ρ, c)) : MvPowerSeries (PVar X.n) K) := by
          funext x
          simp [rowForm, toW_same, toW_ne (one_sub_ne g).symm]
        have e2 : (fun x => rowForm g E v' ρ ⟨1 - g, x⟩) = fun x => ∑ c, v' c x •
            (MvPowerSeries.X (Sum.inr (ρ, c)) : MvPowerSeries (PVar X.n) K) := by
          funext x
          simp [rowForm, toW_same, toW_ne (one_sub_ne g)]
        rw [e1, e2,
          ← coe_substAlgHom (hasSubst_of_constantCoeff_zero fun x => cc_linear (fun c => E c x) _),
          ← coe_substAlgHom (hasSubst_of_constantCoeff_zero fun x => cc_linear (fun c => v' c x) _)]
        simp only [map_sum, map_smul]
    rw [hF, jetAt0_rowForm, map_mul, map_pow, map_pow, detL, detR, AlgHom.map_det, AlgHom.map_det]
    have d1 := det_change g p Ab
    have d2 := det_change (1 - g) p' Y
    simp only [← hv] at d2
    have d1' : ((MvPolynomial.aeval (Sum.elim
        (fun u : Fin X.n × Fin X.n => ∑ x, MvPolynomial.C (E u.2 x) * MvPolynomial.X (u.1, (⟨g, x⟩ : WV I)))
        (fun u : Fin X.n × Fin X.n => ∑ x, MvPolynomial.C (v' u.2 x) *
          MvPolynomial.X (u.1, (⟨1 - g, x⟩ : WV I)))) : MvPolynomial (PVar X.n) K →ₐ[K] _).mapMatrix
        (Matrix.of fun b c : Fin X.n => MvPolynomial.X (Sum.inl (b, c)))).det =
        MvPolynomial.C (Matrix.of Ab).det * letterDet K g p := by
      rw [← d1]; congr 1; refine Matrix.ext fun b c => ?_; simp [hE]
    have d2' : ((MvPolynomial.aeval (Sum.elim
        (fun u : Fin X.n × Fin X.n => ∑ x, MvPolynomial.C (E u.2 x) * MvPolynomial.X (u.1, (⟨g, x⟩ : WV I)))
        (fun u : Fin X.n × Fin X.n => ∑ x, MvPolynomial.C (v' u.2 x) *
          MvPolynomial.X (u.1, (⟨1 - g, x⟩ : WV I)))) : MvPolynomial (PVar X.n) K →ₐ[K] _).mapMatrix
        (Matrix.of fun b c : Fin X.n => MvPolynomial.X (Sum.inr (b, c)))).det =
        MvPolynomial.C (Matrix.of Y).det * letterDet K (1 - g) p' := by
      rw [← d2]; congr 1; refine Matrix.ext fun b c => ?_; simp
    rw [d1', d2', mul_pow, mul_pow, mul_mul_mul_comm, ← map_pow, ← map_pow, ← map_mul, jetAt0_C_mul]
    exact v_le_of_int_mul (((ge_det _ hAb).pow _).mul_int ((ge_det _ hY).pow _))
end GlobalTheory.MinorShiftJet
