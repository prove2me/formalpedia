-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.lie_weight_at_most_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:03:42.428156+00:00
-- url     : https://prove2.me/submissions/8533e58c-7e83-474f-912e-65127ea9f718

import Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Definitions.hex_32.hex_b1.Def_Lemmata_GeneralBFactSecondAltForm_Imports
import Definitions.hex_77.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLAtMost
import Theorems.hex_f6.hex_0a.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLAM_eig_zero
import Theorems.hex_9f.hex_93.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLAM_eig_mem
import Theorems.hex_31.hex_c4.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLAM_schur_core
import Theorems.hex_f6.hex_24.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLAM_inv_mul_uh
import Theorems.hex_b7.hex_7b.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLAM_mul_inv_uh
import Theorems.hex_c3.hex_e4.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLAM_geom_fr
import Theorems.hex_b6.hex_74.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLAM_fib_intertwine
import Theorems.hex_fc.hex_9b.Thm_Formalism_FourierDecayAlt_P5_Kfp_sep_real
import Theorems.hex_31.hex_d5.Thm_Formalism_FourierDecayAlt_P_BigCellInversePair_uw_inv
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_4a.hex_af.Thm_Formalism_FourierDecayAlt_P_FrameEntries_inv_mul_uh
import Theorems.hex_ae.hex_c3.Thm_Formalism_FourierDecayAlt_P_FrameEntries_mul_inv_uh
import Theorems.hex_a6.hex_55.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_frame_sub
import Theorems.hex_b1.hex_67.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_hzz
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_27.hex_c2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_inv
import Theorems.hex_4d.hex_c6.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_87.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx3_glev_mul
import Theorems.hex_eb.hex_c5.Thm_Formalism_FourierDecayAlt_P_Qx3_uw_glev
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_6d.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx8_capRep_intertwine
import Theorems.hex_e9.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx8_first_projection_preserves_ok
import Theorems.hex_a8.hex_27.Thm_Formalism_FourierDecayAlt_P_Qx8_frame_sub
import Theorems.hex_c2.hex_d7.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_UH
import Theorems.hex_d5.hex_10.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_mulVec
import Theorems.hex_a5.hex_b4.Thm_Formalism_FourierDecayAlt_P_Qx8_inv_mulVec_uh
import Theorems.hex_37.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx8_inv_mul_uh
import Theorems.hex_e9.hex_89.Thm_Formalism_FourierDecayAlt_P_Qx8_mul_inv_uh
import Theorems.hex_b0.hex_14.Thm_Formalism_FourierDecayAlt_P_Qx8_second_projection_preserves_ok
import Theorems.hex_7e.hex_54.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_uw_mul
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_c7.hex_66.Thm_Formalism_FourierDecayAlt_P_branching_compact
import Theorems.hex_b0.hex_ef.Thm_Formalism_FourierDecayAlt_P_frame_general_linear
import Theorems.hex_f1.hex_3e.Thm_Formalism_FourierDecayAlt_P_qr_branching_of
import Theorems.hex_e8.hex_7e.Thm_Formalism_FourierDecayAlt_Q_EabLie_glev_mul
import Theorems.hex_1b.hex_82.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_frame_sub
import Theorems.hex_2e.hex_b8.Thm_Formalism_FourierDecayAlt_Q_TPresLie_glev_mul
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_82.hex_f3.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_mul
import Theorems.hex_d4.hex_d7.Thm_QnRdSkewW_glev_mul
import Theorems.hex_30.hex_7f.Thm_QnYLeibnizW_glev_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx8
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : KLAtMost := by
  classical
  intro Wp Wq _ _ _ _ _ _ P z z' π π' hPl hk g hg hGG Fr hFr ρ E Z hEf hZf hEe hZe hEn
  obtain ⟨hOK, hz, hz', hTz, hTz', hπ, hπ'⟩ := id hPl
  obtain ⟨-, hrep, hcont, -, -, -⟩ := id hπ
  obtain ⟨-, hrep', hcont', -, -, -⟩ := id hπ'
  have hT : 0 < Tz P.k P.r z := by rw [hTz]; exact hOK.T_pos
  have hT' : 0 < Tz P.k P.r z' := by rw [hTz']; exact hOK.T'_pos
  obtain ⟨e', f, s, c, s₂, c₂, hs, hs₂, he', hf, ⟨he1, he2, he3⟩, ⟨hf1, hf2, hf3⟩, hFe, hFf⟩ :=
    KLAM.geom_fr hz hz' hT hT' hg hGG hFr
  have hBr : Q.Branching := qr_branching_of branching_compact
  obtain ⟨S', hInt', hirr', hcap'⟩ := hBr Wq (P1 P) (first_projection_preserves_ok hOK) rfl z' e' π' hz' hT' hπ' he1 he2 he3
  obtain ⟨S, hInt, hirr, hcap⟩ := hBr Wp (P2 P) (second_projection_preserves_ok hOK) rfl z (g *ᵥ f) π hz hT hπ hf1 hf2 hf3
  have hgl' := (frame_general_linear Wq P.k P.r (P.k - 1) z' π' Fr ⟨hrep', hcont'⟩ (frame_sub hFr (by simp))).2
  have hgl := (frame_general_linear Wp P.k P.r (P.k - 1) z π (fun a => g *ᵥ Fr a) ⟨hrep, hcont⟩
    (frame_sub hFf (by simp))).2

  have hC' : ∀ (σ : M.Ty (P1 P)) (Y : ℂ), ∀ v ∈ S' σ,
      qdet (Qr.EB π' Fr) (Y + ((P.k : ℂ) - 2) / 2) v = M.xC (P1 P) σ Y • v := by
    intro σ Y v hv
    rw [← hgl']
    have := hcap' Fr hFe σ (Y + ((P.k : ℂ) - 2) / 2) v hv
    rw [show Y + ((P.k : ℂ) - 2) / 2 - (((P1 P).k : ℂ) - 2) / 2 = Y from add_sub_cancel_right _ _] at this
    exact this
  have hC : ∀ (τ : M.Ty (P2 P)) (Y : ℂ), ∀ w ∈ S τ,
      qdet (Qr.EB π (fun a => g *ᵥ Fr a)) (Y + ((P.k : ℂ) - 2) / 2) w = M.xC (P2 P) τ Y • w := by
    intro τ Y w hw
    rw [← hgl]
    have := hcap (fun a => g *ᵥ Fr a) hFf τ (Y + ((P.k : ℂ) - 2) / 2) w hw
    rw [show Y + ((P.k : ℂ) - 2) / 2 - (((P2 P).k : ℂ) - 2) / 2 = Y from add_sub_cancel_right _ _] at this
    exact this

  have hCX : ∀ X ∈ FibAt P.k P.r z z' π π' g, ∀ (Y : ℂ) (v : Wq),
      X (qdet (Qr.EB π' Fr) (Y + ((P.k : ℂ) - 2) / 2) v) =
        qdet (Qr.EB π (fun a => g *ᵥ Fr a)) (Y + ((P.k : ℂ) - 2) / 2) (X v) := by
    intro X hX Y v
    rw [← hgl', ← hgl]
    exact capRep_intertwine hFr hrep' hcont' hg.1 X
      (fun h' hh' hy v => KLAM.fib_intertwine hrep hg hX hh' hy v) _ v

  obtain ⟨Y1, hY1⟩ := Formalism.FourierDecayAlt.P5.Kfp.sep_real (first_projection_preserves_ok hOK)
  obtain ⟨Y2, hY2⟩ := Formalism.FourierDecayAlt.P5.Kfp.sep_real (second_projection_preserves_ok hOK)
  have sep1 : ∀ σ σ' : M.Ty (P1 P), σ ≠ σ' → ∃ Y, M.xC (P1 P) σ Y ≠ M.xC (P1 P) σ' Y :=
    fun σ σ' h => ⟨(Y1 : ℂ), fun h0 => h (hY1 h0)⟩
  have sep2 : ∀ τ τ' : M.Ty (P2 P), τ ≠ τ' → ∃ Y, M.xC (P2 P) τ Y ≠ M.xC (P2 P) τ' Y :=
    fun τ τ' h => ⟨(Y2 : ℂ), fun h0 => h (hY2 h0)⟩

  have hkill : ∀ X : Wq →L[ℂ] Wp, CapEig P π' Fr ρ X → ∀ σ : M.Ty (P1 P),
      (∃ Y, M.xC (P1 P) σ Y ≠ M.xC P ρ Y) → ∀ v ∈ S' σ, X v = 0 := by
    intro X hX σ ⟨Y, hY⟩ v hv
    have h1 := hX Y v
    rw [hC' σ Y v hv, map_smul] at h1
    have h2 : (M.xC (P1 P) σ Y - M.xC P ρ Y) • X v = 0 := by rw [sub_smul, h1, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hY)
  have htop' : ⨆ σ, S' σ = ⊤ := hInt'.submodule_iSup_eq_top
  have htop : ⨆ τ, S τ = ⊤ := hInt.submodule_iSup_eq_top

  obtain ⟨σ0, v0, hv0, hEv0⟩ : ∃ σ0, ∃ v ∈ S' σ0, E v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hEn
    ext v
    have hv : v ∈ ⨆ σ, S' σ := by rw [htop']; trivial
    induction hv using Submodule.iSup_induction' with
    | mem σ w hw => simpa using hcon σ w hw
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, ContinuousLinearMap.zero_apply] at ha hb ⊢; rw [ha, hb, add_zero]
  have hx0 : ∀ Y, M.xC (P1 P) σ0 Y = M.xC P ρ Y := by
    by_contra h
    push Not at h
    exact hEv0 (hkill E hEe σ0 h v0 hv0)

  have hstab : ∀ σ : M.Ty (P1 P), ∀ h0 ∈ UWset P.k P.r z', h0 *ᵥ e' = e' → ∀ v ∈ S' σ, π' h0 v ∈ S' σ := by
    intro σ h0 hh0 he0 v hv
    have hFe2 : Q.IsFrameOf P.k P.r [e', z'] Fr := frame_sub hFe (by simp)
    have hF0 : Q.IsFrameOf P.k P.r [z', e'] (fun a => h0 *ᵥ Fr a) := by
      refine ⟨fun a => inWb_mulVec (uw_glev (Fin.last P.r) hh0) (hFe.1 a), fun a b => ?_, fun a w hw => ?_⟩
      · rw [herm_UH hh0.1]; exact hFe.2.1 a b
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · rw [← hh0.2.2, herm_UH hh0.1]; exact hFe.2.2 a _ (by simp)
        · rw [← he0, herm_UH hh0.1]; exact hFe.2.2 a _ (by simp)
    have hgl0 := (frame_general_linear Wq P.k P.r (P.k - 1) z' π' (fun a => h0 *ᵥ Fr a) ⟨hrep', hcont'⟩
      (frame_sub hF0 (by simp))).2
    have hmov : ∀ (w : ℂ) (x : Wq), π' h0 (capRep P.k P.r π' Fr w x) =
        capRep P.k P.r π' (fun a => h0 *ᵥ Fr a) w (π' h0 x) := by
      intro w x
      refine capRep_intertwine hFe2 hrep' hcont' hh0.1 (π' h0) (fun h' hh' _ u => ?_) w x
      have hc : h0 * h' * h0⁻¹ ∈ UWset P.k P.r z' := LieBracketMultiplication.uw_mul (LieBracketMultiplication.uw_mul hh0 hh') (LieBracketMultiplication.uw_inv hh0)
      have e1 : h0 * h' * h0⁻¹ * h0 = h0 * h' := by
        rw [Matrix.mul_assoc, KLAM.inv_mul_uh hh0.1, Matrix.mul_one]
      have := hrep'.2 _ hc _ hh0
      rw [e1, hrep'.2 _ hh0 _ hh'] at this
      have e2 := congrArg (fun L : Wq →L[ℂ] Wq => L u) this
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply] at e2
      exact e2
    refine KLAM.eig_mem S' htop' (fun Y => qdet (Qr.EB π' (fun a => h0 *ᵥ Fr a)) (Y + ((P.k : ℂ) - 2) / 2))
      (fun τ => M.xC (P1 P) τ) (fun τ Y w hw => ?_) σ (fun τ h => sep1 τ σ h) (fun Y => ?_)
    · rw [← hgl0]
      have := hcap' (fun a => h0 *ᵥ Fr a) hF0 τ (Y + ((P.k : ℂ) - 2) / 2) w hw
      rw [show Y + ((P.k : ℂ) - 2) / 2 - (((P1 P).k : ℂ) - 2) / 2 = Y from add_sub_cancel_right _ _] at this
      exact this
    · show qdet (Qr.EB π' (fun a => h0 *ᵥ Fr a)) (Y + ((P.k : ℂ) - 2) / 2) (π' h0 v) = _
      rw [← hgl0, ← hmov, hgl', hC' σ Y v hv, map_smul]

  have heigE : ∀ X ∈ FibAt P.k P.r z z' π π' g, ∀ v ∈ S' σ0, ∀ Y,
      qdet (Qr.EB π (fun a => g *ᵥ Fr a)) (Y + ((P.k : ℂ) - 2) / 2) (X v) = M.xC (P1 P) σ0 Y • X v := by
    intro X hX v hv Y
    rw [← hCX X hX, hC' σ0 Y v hv, map_smul]
  obtain ⟨τ0, hτ0⟩ : ∃ τ0 : M.Ty (P2 P), ∀ Y, M.xC (P2 P) τ0 Y = M.xC (P1 P) σ0 Y := by
    by_contra h
    push Not at h
    exact hEv0 (KLAM.eig_zero S htop
      (fun Y => qdet (Qr.EB π (fun a => g *ᵥ Fr a)) (Y + ((P.k : ℂ) - 2) / 2)) (fun τ => M.xC (P2 P) τ)
      (fun τ Y w hw => hC τ Y w hw) (M.xC (P1 P) σ0) h (heigE E hEf v0 hv0))
  have hmemS : ∀ X ∈ FibAt P.k P.r z z' π π' g, ∀ v ∈ S' σ0, X v ∈ S τ0 := by
    intro X hX v hv
    refine KLAM.eig_mem S htop (fun Y => qdet (Qr.EB π (fun a => g *ᵥ Fr a)) (Y + ((P.k : ℂ) - 2) / 2))
      (fun τ => M.xC (P2 P) τ) (fun τ Y w hw => hC τ Y w hw) τ0 (fun τ h => sep2 τ τ0 h) (fun Y => ?_)
    show _ = M.xC (P2 P) τ0 Y • X v
    rw [hτ0 Y]
    exact heigE X hX v hv Y

  have hfix_y : ∀ h' : Q.Mx P.k P.r, h' *ᵥ z' = z' → h' *ᵥ e' = e' → h' *ᵥ (g⁻¹ *ᵥ z) = g⁻¹ *ᵥ z := by
    intro h' hz'h he'h
    have h1 : h' *ᵥ e' = s • (h' *ᵥ (g⁻¹ *ᵥ z) + c • z') := by
      rw [he', Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hz'h]
    rw [he'h, he'] at h1
    have h2 := smul_right_injective _ hs h1
    exact (add_right_cancel h2).symm

  obtain ⟨c0, hc0⟩ := KLAM.schur_core (S' σ0) (S τ0)
    ((fun h => (π' h : Wq →ₗ[ℂ] Wq)) '' {h | h ∈ UWset P.k P.r z' ∧ h *ᵥ e' = e'})
    ((fun h => (π h : Wp →ₗ[ℂ] Wp)) '' {h | h ∈ UWset P.k P.r z ∧ h *ᵥ (g *ᵥ f) = g *ᵥ f})
    (fun K hK hst => (hirr' σ0).2 K hK (fun h hh he v hv => hst _ ⟨h, ⟨hh, he⟩, rfl⟩ v hv))
    (fun K hK hst => (hirr τ0).2 K hK (fun h hh he v hv => hst _ ⟨h, ⟨hh, he⟩, rfl⟩ v hv))
    (fun A hA v hv => by
      obtain ⟨h, ⟨hh, he⟩, rfl⟩ := hA
      exact hstab σ0 h hh he v hv)
    (E : Wq →ₗ[ℂ] Wp) (Z : Wq →ₗ[ℂ] Wp) (fun v hv => hmemS E hEf v hv) (fun v hv => hmemS Z hZf v hv)
    (fun A hA => by
      obtain ⟨h, ⟨hh, he⟩, rfl⟩ := hA
      have hy := hfix_y h hh.2.2 he
      refine ⟨(π (g * h * g⁻¹) : Wp →ₗ[ℂ] Wp), ?_, ?_⟩
      · ext v
        exact KLAM.fib_intertwine hrep hg hEf hh hy v
      · ext v
        exact KLAM.fib_intertwine hrep hg hZf hh hy v)
    (fun B hB => by
      obtain ⟨h, ⟨hh, he⟩, rfl⟩ := hB
      set h' := g⁻¹ * h * g with hh'def
      have hgi : g⁻¹ ∈ UH (Hpk P.k P.r) := WeylGroupFacts.uh_inv hg.1
      have hyy : h' *ᵥ (g⁻¹ *ᵥ z) = g⁻¹ *ᵥ z := by
        rw [hh'def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, inv_mulVec_uh hg.1, hh.2.2]
      have hff : h' *ᵥ f = f := by
        rw [hh'def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_mulVec, KLAM.inv_mul_uh hg.1,
          Matrix.one_mulVec]
      have hz'f : z' = s₂⁻¹ • f - c₂ • (g⁻¹ *ᵥ z) := by
        rw [hf, smul_smul, inv_mul_cancel₀ hs₂, one_smul, add_sub_cancel_right]
      have hzz : h' *ᵥ z' = z' := by
        conv_lhs => rw [hz'f]
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hff, hyy, ← hz'f]
      have hee : h' *ᵥ e' = e' := by
        rw [he', Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hyy, hzz]
      have hgl' : g⁻¹ ∈ Q.Glev P.k P.r (Fin.last P.r) := ⟨hgi, fun a ha => ⟨by
          conv_lhs => rw [← (hg.2 a ha).1]
          rw [Matrix.mulVec_mulVec, KLAM.inv_mul_uh hg.1, Matrix.one_mulVec], by
          conv_lhs => rw [← (hg.2 a ha).2]
          rw [Matrix.mulVec_mulVec, KLAM.inv_mul_uh hg.1, Matrix.one_mulVec]⟩⟩
      have hlev := glev_mul (glev_mul hgl' (uw_glev (Fin.last P.r) hh)) hg
      have hmem : h' ∈ UWset P.k P.r z' := ⟨hlev.1, fun a => hlev.2 a (by simp), hzz⟩
      refine ⟨(π' h' : Wq →ₗ[ℂ] Wq), ⟨h', ⟨hmem, hee⟩, rfl⟩, ?_⟩
      have hconj : g * h' * g⁻¹ = h := by
        rw [hh'def, show g * (g⁻¹ * h * g) * g⁻¹ = (g * g⁻¹) * h * (g * g⁻¹) by simp only [Matrix.mul_assoc],
          KLAM.mul_inv_uh hg.1, Matrix.one_mul, Matrix.mul_one]
      ext v
      have := KLAM.fib_intertwine hrep hg hEf hmem hyy v
      rw [hconj] at this
      exact this)
    ⟨v0, hv0, hEv0⟩

  refine ⟨c0, ?_⟩
  ext v
  have hv : v ∈ ⨆ σ, S' σ := by rw [htop']; trivial
  induction hv using Submodule.iSup_induction' with
  | mem σ w hw =>
    by_cases hσ : σ = σ0
    · subst hσ
      exact hc0 w hw
    · have hd : ∃ Y, M.xC (P1 P) σ Y ≠ M.xC P ρ Y := by
        obtain ⟨Y, hY⟩ := sep1 σ σ0 hσ
        exact ⟨Y, by rw [← hx0 Y]; exact hY⟩
      rw [ContinuousLinearMap.smul_apply, hkill Z hZe σ hd w hw, hkill E hEe σ hd w hw, smul_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
