-- Prove2me | solution 1 for Formalism.L2.Col.regModZX_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:26:02.026745+00:00
-- url     : https://prove2.me/submissions/18b7a8aa-e061-4635-a7be-5d7f452e1006

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
import Theorems.hex_de.hex_d2.Thm_Formalism_L2_Col_trRep_asAlgebraHom_ne_zero_of_mul_v0eZ_ne_zero
import Theorems.hex_15.hex_8b.Thm_Formalism_L2_Col_normOne_integer_is_torsion
import Theorems.hex_5b.hex_35.Thm_Formalism_L2_Col_stabilizer_eq_scalar_mul_permMatrix
import Theorems.hex_98.hex_68.Thm_Formalism_L2_Col_torsionCenter_val
import Theorems.hex_14.hex_e8.Thm_Formalism_L2_Col_torsionCenter_scalar_X
import Theorems.hex_dd.hex_e9.Thm_Formalism_L2_Col_character_permutation_X_trivial
import Theorems.hex_a5.hex_4f.Thm_Formalism_L2_Col_levelGroup_X_block
import Theorems.hex_7c.hex_cb.Thm_Formalism_L2_Col_restrict_eq_one_of_mem_blockLevel
import Theorems.hex_50.hex_b3.Thm_Formalism_L2_Col_restrict_diagonalBlock
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_15.hex_4c.Thm_Formalism_L2_Col_Fields_Ok_f_pos
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem
import Theorems.hex_39.hex_97.Thm_Formalism_L2_Col_diagEmb_mem_blockUT
import Theorems.hex_46.hex_12.Thm_Formalism_L2_Col_diagEmb_val
import Theorems.hex_4e.hex_2f.Thm_Formalism_L2_Col_nzExt_ne_zero
import Theorems.hex_d0.hex_e0.Thm_Formalism_L2_Col_nz_ge_of_fix
import Theorems.hex_5f.hex_35.Thm_Formalism_L2_Col_nz_r_pos
import Theorems.hex_14.hex_37.Thm_Formalism_L2_Col_nz_rhoV_perm
import Theorems.hex_eb.hex_f4.Thm_Formalism_L2_Col_nz_root_one
import Theorems.hex_e7.hex_39.Thm_Formalism_L2_Col_nz_sg_const
import Theorems.hex_81.hex_fd.Thm_Formalism_L2_Col_permGL_val
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_ed.hex_1d.Thm_P2M_Formalism_L2_Col_X__pos_7a6ec97530f8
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (hW : W.Ok)
    (hpar : ∀ a : Fin (R.N R.m - 1), R.r ≤ a.val → Even (∑ τ, (W.sgTrue τ).w (posX R a))) (hg : ∀ i, 2 * X.f + 1 < Pr.g i)
    (hξ : XiSign Pr sel (mu : Chr X.F X.E X.K))
    (hlam : ∃ w1 ∈ Pr.vG 0, ∃ c : ℕ → 𝓞 X.E, (∀ i < R.r, c i ∉ w1.asIdeal) ∧
      ∀ i i', i < R.r → i' < R.r → ∀ z : 𝓞 X.E, star ((z : 𝓞 X.E) : X.E) * ((z : 𝓞 X.E) : X.E) = 1 →
        c i' - z * c i ∈ w1.asIdeal → i' = i) :
    RegModZX W Ch sel mu := by
  have : NeZero (R.N R.m - 1) := ⟨(X'_pos R).ne'⟩
  obtain ⟨w1, h1, c, hc0, hc⟩ := hlam
  obtain ⟨w2, h2⟩ : (Pr.vG 1).Nonempty := by
    rw [← Finset.card_pos, hPr.vG_card]
    exact hX.f_pos
  have hne : w2 ≠ w1 := fun h => hPr.g_ne (by rw [← hPr.vG_norm 0 w1 h1, ← hPr.vG_norm 1 w2 h2, h])
  have m1 : w1 ∈ Pr.vGs := Finset.mem_union_left _ h1
  have m2 : w2 ∈ Pr.vGs := Finset.mem_union_right _ h2
  let W1 : rowSG Pr sel mu := ⟨w1, Finset.mem_union_left _ m1⟩
  let W2 : rowSG Pr sel mu := ⟨w2, Finset.mem_union_left _ m2⟩
  have hW12 : W2 ≠ W1 := fun h => hne (congrArg Subtype.val h)
  have hr : 0 < R.r := nz_r_pos R
  have hn : R.r < R.N R.m - 1 := by
    rw [rank_X'_eq R]
    have := Nat.mul_pos (by have := R.two_le_m; omega : 0 < R.m) (nz_t_pos R)
    omega
  let cF : Fin (R.N R.m - 1) → 𝓞 X.E := fun b => c b.val
  let bl := List.replicate R.m R.t
  have hstab := fun (γ : UF X.E (R.N R.m - 1)) (g : GLG X.E (R.N R.m - 1) (rowSG Pr sel mu))
      (hg2 : g W2 ∈ blockUT _ _ R.r bl) (hg1 : g W1 ∈ blockUT _ _ R.r bl) e =>
    stabilizer_eq_scalar_mul_permMatrix hX (posX R) bl hr hn cF W1 W2 hW12 (fun i hi => hc0 i.val hi)
      (fun i i' hi hi' z hz hm => Fin.ext (hc i.val i'.val hi hi' z hz hm)) (hPr.g_prime 0) (hPr.g_mem h1) (hg 0) γ g hg2 hg1 e
  have hinj : Function.Injective (v0Z (E := X.E) Pr.vGs R.r) := by
    rw [injective_iff_map_eq_one]
    intro ζ hζ
    have e := congrArg (fun g : G0 X.E Pr.vGs R.r => Units.val (g ⟨w1, m1⟩) ⟨0, hr⟩ ⟨0, hr⟩) hζ
    simp only at e
    rw [torsionCenter_val, Matrix.diagonal_apply_eq, Pi.one_apply, Units.val_one, Matrix.one_apply_eq] at e
    have h1' := nz_root_one hX w1 (hPr.g_prime 0) (hPr.g_mem h1) (hg 0) (torsion_normOne hX.conjE ζ)
      (by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, e, map_one, sub_self])
    exact Subtype.ext (Units.ext h1')
  intro a ha
  refine trRep_asAlgebraHom_ne_zero_of_mul_v0eZ_ne_zero (rowVal W (rowSG Pr sel mu)) (rowTyKK Ch sel mu).inv (unipotentGroupBlockEmbedding Pr sel mu (r_le_X' R))
    (rowTyKK_inv_normBy_g0Hat Ch sel mu) (v0Z Pr.vGs R.r) (torsionScalarCharacterAtBase W Ch sel mu) hinj (torsionCenter_scalar_X W Ch sel mu hX)
    (nzPt (v0Fr (posX R) R.r cF W1)) (nzExt X.K W.sgTrue) (nzExt_ne_zero _ _) ?_ ?_ a ha
  · intro γ h e
    obtain ⟨z, s, hz, hsfix, hco, hγ, hhw⟩ := hstab γ h.1 (HK_le_blockUT _ _ _ _ (levelGroup_X_block Ch sel mu h W2 m2))
      (HK_le_blockUT _ _ _ _ (levelGroup_X_block Ch sel mu h W1 m1)) e
    have hz1 : z = 1 := by
      have h0 := (mem_HK.mp (levelGroup_X_block Ch sel mu h W1 m1)).2 ⟨0, lt_trans hr hn⟩ ⟨0, lt_trans hr hn⟩ hr hr
      rw [hhw, if_pos (hsfix _ hr).symm, Matrix.one_apply_eq] at h0
      exact nz_root_one hX w1 (hPr.g_prime 0) (hPr.g_mem h1) (hg 0) hz
        (by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h0, map_one, sub_self])
    subst hz1
    have hγ' : ufGL X.E _ γ = permGL X.E (posX R * s * (posX R)⁻¹) := by
      apply Units.ext
      ext i j
      rw [hγ, permGL_val, pM_apply, map_one]
    have hh' : ∀ w, h.1 w = permGL _ s := fun w => by
      apply Units.ext
      ext i j
      rw [hhw, permGL_val, pM_apply, map_one]
    rw [character_permutation_X_trivial Ch sel mu hPr hCh hξ s hsfix hco h hh', Units.val_one, one_smul]
    show rhoV X.emb W.sgTrue (ufGL X.E _ γ) (nzExt X.K W.sgTrue) = _
    rw [hγ']
    have hx : ∀ x, (posX R * s * (posX R)⁻¹) x = posX R (s ((posX R)⁻¹ x)) := fun _ => rfl
    have hx' : ∀ x, posX R ((posX R)⁻¹ x) = x := fun x => by simp
    apply nz_rhoV_perm
    · intro τ x
      rw [hx]
      by_cases hb : ((posX R)⁻¹ x).val < R.r
      · rw [hsfix _ hb, hx']
      · rw [nz_sg_const hW τ _ _ ((nz_ge_of_fix s hsfix _).mpr (Nat.not_lt.mp hb)) (Nat.not_lt.mp hb) (hco _), hx']
    · intro x hne'
      rw [hx] at hne'
      have hb : ¬ ((posX R)⁻¹ x).val < R.r := fun hb => hne' (by rw [hsfix _ hb, hx'])
      have := hpar _ (Nat.not_lt.mp hb)
      rwa [hx'] at this
  · intro γ h t e
    have hD : ∀ (w : rowSG Pr sel mu) (hw : w.1 ∈ Pr.vGs),
        unipotentGroupBlockEmbedding Pr sel mu (r_le_X' R) t w = diagEmb _ (r_le_X' R) (t ⟨w.1, hw⟩) := fun w hw => extGLG_of_mem _ w hw
    have hgb : ∀ (w : rowSG Pr sel mu) (hw : w.1 ∈ Pr.vGs), (h.1 * unipotentGroupBlockEmbedding Pr sel mu (r_le_X' R) t) w ∈ blockUT _ _ R.r bl := by
      intro w hw
      rw [Pi.mul_apply, hD w hw]
      exact Subgroup.mul_mem _ (HK_le_blockUT _ _ _ _ (levelGroup_X_block Ch sel mu h w hw)) (diagEmb_mem_blockUT _ _ _)
    obtain ⟨z, s, hz, hsfix, -, -, hhw⟩ := hstab γ (h.1 * unipotentGroupBlockEmbedding Pr sel mu (r_le_X' R) t) (hgb W2 m2) (hgb W1 m1) e
    obtain ⟨ζ, hζ⟩ := normOne_integer_is_torsion hX.conjE hz
    refine ⟨ζ, funext fun w => ?_⟩
    let W' : rowSG Pr sel mu := ⟨w.1, Finset.mem_union_left _ w.2⟩
    have e2 : restr (r_le_X' R) (Units.val ((h.1 * unipotentGroupBlockEmbedding Pr sel mu (r_le_X' R) t) W')) = Units.val (t w) := by
      rw [Pi.mul_apply, hD W' w.2, Units.val_mul, restr_mul (r_le_X' R) bl _ (diagEmb_mem_blockUT (r_le_X' R) bl (t ⟨w.1, w.2⟩)),
        restrict_eq_one_of_mem_blockLevel (r_le_X' R) bl (levelGroup_X_block Ch sel mu h W' w.2), one_mul, diagEmb_val, restrict_diagonalBlock]
    apply Units.ext
    ext a b
    rw [torsionCenter_val, Matrix.diagonal_apply, hζ, ← e2]
    simp only [restr, Matrix.submatrix_apply]
    rw [hhw, hsfix _ (show (Fin.castLE (r_le_X' R) b).val < R.r from b.2)]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (fun e => hab (Fin.castLE_injective (r_le_X' R) e)), if_neg hab]
end Formalism.L2.Col
