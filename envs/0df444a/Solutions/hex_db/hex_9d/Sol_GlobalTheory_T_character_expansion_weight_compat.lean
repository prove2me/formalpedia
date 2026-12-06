-- Prove2me | solution 1 for GlobalTheory.T.character_expansion_weight_compat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:30:53.545554+00:00
-- url     : https://prove2.me/submissions/4824c310-18ef-4e88-a7ec-8b4406df8f83

import Mathlib
import Definitions.hex_61.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterExpansionWeightCompat
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_58.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterExpansionWeightCompatStatement
import Theorems.hex_94.hex_26.Thm_Formalism_IndefR_FWT_archM_eq
import Theorems.hex_37.hex_96.Thm_GlobalTheory_FockCompare_RealAction_infMat_mem_UH
import Theorems.hex_5d.hex_c0.Thm_GlobalTheory_HolRead_AdExt_archM_eq
import Theorems.hex_78.hex_68.Thm_GlobalTheory_HolRead_AdExt_conjAt_unitLie
import Theorems.hex_13.hex_6b.Thm_GlobalTheory_HolRead_AdExt_exists_torus
import Theorems.hex_1a.hex_e5.Thm_GlobalTheory_HolRead_AdExt_fderiv_atPlace
import Theorems.hex_c9.hex_e7.Thm_GlobalTheory_HolRead_AdExt_isUnit_det_of_sign
import Theorems.hex_7c.hex_e8.Thm_GlobalTheory_HolRead_AdExt_mat_unitFr
import Theorems.hex_6f.hex_8c.Thm_GlobalTheory_HolRead_AdExt_toLie_I
import Theorems.hex_28.hex_2f.Thm_GlobalTheory_HolRead_AdExt_toLie_val
import Theorems.hex_a7.hex_5c.Thm_GlobalTheory_HolRead_Descent_archM_eq_of_frIs
import Theorems.hex_72.hex_10.Thm_GlobalTheory_HolRead_Descent_archM_mul
import Theorems.hex_5d.hex_6d.Thm_GlobalTheory_HolRead_Descent_lact_mul
import Theorems.hex_6f.hex_01.Thm_GlobalTheory_HolRead_Descent_lact_rmul
import Theorems.hex_01.hex_5b.Thm_GlobalTheory_HolRead_ToHol_bchar_shift
import Theorems.hex_4c.hex_63.Thm_GlobalTheory_HolRead_ToHol_det_ne_of_frame
import Theorems.hex_f9.hex_d5.Thm_GlobalTheory_HolRead_ToHol_differentiable_det
import Theorems.hex_12.hex_12.Thm_GlobalTheory_HolRead_ToHol_unitary_of_frames
import Theorems.hex_5d.hex_47.Thm_GlobalTheory_SepCusp_exists_threshold
import Theorems.hex_a4.hex_8e.Thm_GlobalTheory_SepCusp_nonempty_type
import Theorems.hex_64.hex_17.Thm_GlobalTheory_SepCusp_sum_le_of_unimodal
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_e1.hex_1b.Thm_GlobalTheory_SmoothForms_RealPts_realPoints
import Theorems.hex_c3.hex_2d.Thm_GlobalTheory_SmoothForms_RealPts_tauE_injective
import Theorems.hex_ae.hex_f2.Thm_GlobalTheory_SmoothForms_isExpFam_expInf
import Theorems.hex_3e.hex_94.Thm_GlobalTheory_SmoothForms_isSmoothInf_iff
import Theorems.hex_c9.hex_b7.Thm_GlobalTheory_SmoothForms_smooth_iff
import Theorems.hex_ae.hex_0c.Thm_GlobalTheory_T_differentiableOn_frames_of_killedNilpotentDerivative
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_T_exists_extension_torusEquivariant_orthonormalFrames
import Theorems.hex_b7.hex_35.Thm_GlobalTheory_T_gramSchmidt_flagDomain_orthonormalFrames
import Theorems.hex_e6.hex_0d.Thm_GlobalTheory_UnitFrameReal_gram_iff
import Theorems.hex_5c.hex_35.Thm_GlobalTheory_UnitFrameReal_negFirst_unit
import Theorems.hex_5a.hex_a6.Thm_GlobalTheory_UnitarySplit_real_finite_split
import Theorems.hex_c5.hex_eb.Thm_P2M_GlobalTheory_HolRead_ToHol_archM_mul__13ce2af2a1e3
import Theorems.hex_61.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FactorialDivisibilityBounds_nfac_div
import Theorems.hex_c1.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FactorialDivisibilityBounds_rfac_eq
import Theorems.hex_39.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FactorialDivisibilityBounds_rfac_of_zero
import Theorems.hex_5c.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FactorialDivisibilityBounds_rho_pos
import Theorems.hex_69.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_FD_CuspCoefficientFlow_fj_diffOn
import Theorems.hex_e8.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_fj_flow_real
import Theorems.hex_97.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowCoefficientBounds_fj_bound
import Theorems.hex_b2.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowCoefficientBounds_nfac_pos
import Theorems.hex_9d.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_c_pos
import Theorems.hex_2c.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_hG_of
import Theorems.hex_0b.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_hsg_of
import Theorems.hex_e6.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_maj_eq
import Theorems.hex_6d.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveMinorUnits_mN_down
import Theorems.hex_8d.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveMinorUnits_mN_pos
import Theorems.hex_63.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveMinorUnits_mN_top
import Theorems.hex_7c.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveMinorUnits_mN_up
import Theorems.hex_79.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveMinorUnits_mN_zero
import Theorems.hex_02.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_FD_emb_ne_zero
import Theorems.hex_64.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_FD_flowDomainCriterion_holds
import Theorems.hex_16.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_emb
import Theorems.hex_45.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_FD_holomorphic_periodicity_extension
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.UnitFrameReal
theorem unit_frames : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (r : ℕ) (hr : V.rank = r) (X : Data D.host.E r) (x : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ), IsInfFam θ → ModelOf V hr X → NegFirst V X.p0 x → (∀ u y, FrIs θ V hr X x u y → IsUnitFr X y) ∧ (∀ y, IsUnitFr X y → ∃ u ∈ GinfC V, FrIs θ V hr X x u y) ∧ (∀ u, ∃ y, FrIs θ V hr X x u y) ∧ (∀ u y y', FrIs θ V hr X x u y → FrIs θ V hr X x u y' → y = y') ∧ ∀ u ∈ GinfC V, ∀ u' ∈ GinfC V, ∀ y, FrIs θ V hr X x u y → FrIs θ V hr X x u' y → u = u' := by
  intro D θ V r hr X x hθ hM hx
  subst hr
  obtain ⟨hΨ, hW⟩ := hM
  have hre : ∀ A : Matrix (Fin V.rank) (Fin V.rank) ℂ,
      Matrix.reindex (finCongr (rfl : V.rank = V.rank)) (finCongr rfl) A = A := fun _ => rfl
  have hmem : ∀ ρ, tauE D ρ ∈ X.Ψ := fun ρ => (hΨ _).2 ⟨ρ, rfl⟩
  choose s hs using fun τ : X.Ψ => (hΨ τ.1).1 τ.2
  have hU : ∀ u ρ, (archM V (θ ρ) u)ᴴ * gramAt D V ρ * archM V (θ ρ) u = gramAt D V ρ := fun u ρ =>
    GlobalTheory.FockCompare.RealAction.infMat_mem_UH hθ V u ρ
  have hxu := negFirst_unit hx
  refine ⟨fun u y h τ => ?_, fun y hy => ?_, fun u => ?_, fun u y y' h h' => ?_, fun u hu u' hu' y h h' => ?_⟩
  · rw [h (s τ) τ (hs τ), hre, hs τ, gram_iff V X hW, ← hx (s τ), conjTranspose_mul]
    conv_rhs => rw [← hU u (s τ)]
    simp only [Matrix.mul_assoc]
  · obtain ⟨u, hu, e⟩ := (GlobalTheory.SmoothForms.RealPts.glue θ hθ V).2
      (fun ρ => mat y ⟨tauE D ρ, hmem ρ⟩ * (x ρ)⁻¹) (fun ρ => by
        have h1 := (gram_iff V X hW ρ _).1 (hy ⟨tauE D ρ, hmem ρ⟩)
        rw [← hx ρ] at h1
        show (mat y ⟨tauE D ρ, hmem ρ⟩ * (x ρ)⁻¹)ᴴ * gramAt D V ρ * (mat y ⟨tauE D ρ, hmem ρ⟩ * (x ρ)⁻¹) =
          gramAt D V ρ
        calc _ = ((x ρ)⁻¹)ᴴ * ((mat y ⟨tauE D ρ, hmem ρ⟩)ᴴ * gramAt D V ρ * mat y ⟨tauE D ρ, hmem ρ⟩) * (x ρ)⁻¹ := by
              simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = (x ρ * (x ρ)⁻¹)ᴴ * gramAt D V ρ * (x ρ * (x ρ)⁻¹) := by
              rw [h1]; simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = _ := by rw [Matrix.mul_nonsing_inv _ (hxu ρ)]; simp)
    refine ⟨u, hu, fun ρ τ hτ => ?_⟩
    obtain rfl : τ = ⟨tauE D ρ, hmem ρ⟩ := Subtype.ext hτ
    rw [hre, archM_eq, e ρ, Matrix.nonsing_inv_mul_cancel_right _ _ (hxu ρ)]
  · refine ⟨fun τ => (archM V (θ (s τ)) u * x (s τ) : Matrix _ _ ℂ), fun ρ τ hτ => ?_⟩
    obtain rfl : s τ = ρ := GlobalTheory.SmoothForms.RealPts.tauE_injective D ((hs τ).symm.trans hτ)
    rfl
  · funext τ
    exact (h (s τ) τ (hs τ)).trans (h' (s τ) τ (hs τ)).symm
  · refine ((GlobalTheory.SmoothForms.RealPts.realPoints D).2 θ hθ V).2.2.1 u hu u' hu' fun ρ => ?_
    have h1 : archM V (θ ρ) u * x ρ = archM V (θ ρ) u' * x ρ :=
      (h ρ ⟨tauE D ρ, hmem ρ⟩ rfl).symm.trans (h' ρ ⟨tauE D ρ, hmem ρ⟩ rfl)
    have h2 := congrArg (· * (x ρ)⁻¹) h1
    simp only [Matrix.mul_nonsing_inv_cancel_right _ _ (hxu ρ)] at h2
    exact h2
end GlobalTheory.UnitFrameReal
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.frame_unit_correspondence : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (r : ℕ) (hr : V.rank = r) (X : Data D.host.E r) (x : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ), IsInfFam θ → ModelOf V hr X → NegFirst V X.p0 x → (∀ u y, FrIs θ V hr X x u y → IsUnitFr X y) ∧ (∀ y, IsUnitFr X y → ∃ u ∈ GinfC V, FrIs θ V hr X x u y) ∧ (∀ u, ∃ y, FrIs θ V hr X x u y) ∧ (∀ u y y', FrIs θ V hr X x u y → FrIs θ V hr X x u y' → y = y') ∧ ∀ u ∈ GinfC V, ∀ u' ∈ GinfC V, ∀ y, FrIs θ V hr X x u y → FrIs θ V hr X x u' y → u = u' := by
  first | exact @GlobalTheory.UnitFrameReal.unit_frames | exact GlobalTheory.UnitFrameReal.unit_frames | (intros; apply GlobalTheory.UnitFrameReal.unit_frames <;> assumption)
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolRead.Descent
theorem descent : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → Data D.host.E r) (dict : GA D V → Σ k, Frame (X k).Ψ r) (Kf : Subgroup (GA D V)) (x₀ : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (ψ : GA D V → ℂ), IsInfFam θ → BaseDict θ V hr X dict Kf x₀ → (∀ k, ∀ γ ∈ (X k).Γ, (X k).χ (la k) γ = 1) → (∀ γ ∈ GQ V, ∀ g, ψ (γ * g) = ψ g) → (∀ k ∈ Kf, ∀ g, ψ (g * k) = ψ g) → (∀ (k : Comp) (g : GA D V), ∃ Q : Frame (X k).Ψ r → ℂ, DifferentiableOn ℂ Q (X k).dom ∧ (∀ y ∈ (X k).dom, ∀ b ∈ Bor (X k).Ψ r, Q (rmul y b) = bchar (la k) b * Q y) ∧ ∀ u ∈ GinfC V, ∀ y, FrIs θ V hr (X k) x₀ u y → Q y = ψ (g * u)) → ∃ P : FDSec X, (∀ k, (X k).IsSec (la k) (P k)) ∧ (∀ g, ψ g = P (dict g).1 (dict g).2) ∧ ∀ C : ℝ, (∀ g, ‖ψ g‖ ≤ C) → ∀ k, ∀ y ∈ (X k).dom, (X k).pnorm (la k) (P k) y ≤ C := by
  intro D θ V r hr Comp X dict Kf x₀ la ψ hθ hB hχ hL hR hQ
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hF : ∀ (k : Comp) (h h' : GA D V) (z : Frame (X k).Ψ r), ∀ γ ∈ (X k).Γ,
      dict h = ⟨k, z⟩ → dict h' = ⟨k, lact γ z⟩ → ψ h' = ψ h := by
    intro k h h' z γ hγ e e'
    have key : ∀ p : Σ k, Frame (X k).Ψ r, p = ⟨k, z⟩ →
        ∃ γ' ∈ (X p.1).Γ, dict h' = ⟨p.1, lact γ' p.2⟩ := by
      rintro p rfl
      exact ⟨γ, hγ, e'⟩
    obtain ⟨δ, hδ, κ, hκ, rfl⟩ := hB3 h h' (key _ e)
    rw [hR κ hκ, hL δ hδ]
  have hK : ∀ k : Comp, ∃ Q : Frame (X k).Ψ r → ℂ, DifferentiableOn ℂ Q (X k).dom ∧
      (∀ y ∈ (X k).dom, ∀ b ∈ Bor (X k).Ψ r, Q (rmul y b) = bchar (la k) b * Q y) ∧
      ∀ y, IsUnitFr (X k) y → ∃ h, ∃ γ ∈ (X k).Γ, dict h = ⟨k, lact γ y⟩ ∧ Q y = ψ h := by
    intro k
    obtain ⟨hM, hN, g, rfl⟩ := hB1 k
    obtain ⟨U1, U2, -, U4, -⟩ := GlobalTheory.T.frame_unit_correspondence D θ V r hr (X (dict g).1) x₀ hθ hM hN
    obtain ⟨γ, hγ, hfr, hu⟩ := hB2 g
    obtain ⟨a, ha, hfa⟩ := U2 _ (U1 _ _ hfr)
    have ea := archM_eq_of_frIs hM hN hfr hfa
    obtain ⟨Q, hQ1, hQ2, hQ3⟩ := hQ (dict g).1 (γ * g * a⁻¹)
    refine ⟨Q, hQ1, hQ2, fun y hy => ?_⟩
    obtain ⟨v, hv, hfv⟩ := U2 y hy
    obtain ⟨γ', hγ', y', hd, hfy'⟩ := hu (a⁻¹ * v) (mul_mem (inv_mem ha) hv)
    have hfy : FrIs θ V hr (X (dict g).1) x₀ v y' := by
      intro ρ τ hτ
      rw [hfy' ρ τ hτ, archM_mul V _ (γ * g), ea ρ, ← archM_mul, mul_inv_cancel_left]
    obtain rfl : y' = y := U4 v _ _ hfy hfv
    refine ⟨_, γ', hγ', hd, ?_⟩
    rw [hQ3 v hv _ hfv, ← hL γ hγ (g * (a⁻¹ * v))]
    simp only [mul_assoc]
  choose P hP1 hP2 hP3 using hK
  refine ⟨P, fun k => ⟨hP1 k, hP2 k, fun γ hγ x hx => ?_⟩, fun g => ?_, fun C hC k x hx => ?_⟩
  · obtain ⟨G1, G2, -, -, G5, -⟩ := GlobalTheory.T.gramSchmidt_flagDomain_orthonormalFrames D.host.E r (X k)
    obtain ⟨y, hy, b, hb, rfl⟩ := G2 x hx
    have hy' := G5 y hy γ hγ
    obtain ⟨h, γ₁, hγ₁, hd, he⟩ := hP3 k y hy
    obtain ⟨h', γ₂, hγ₂, hd', he'⟩ := hP3 k _ hy'
    have e : ψ h' = ψ h := by
      refine hF k h h' _ (γ₂ * γ * γ₁⁻¹) (mul_mem (mul_mem hγ₂ hγ) (inv_mem hγ₁)) hd ?_
      rw [hd', ← lact_mul, ← lact_mul, inv_mul_cancel_right]
    rw [hχ k γ hγ, one_mul, lact_rmul, hP2 k _ (G1 _ hy') b hb, hP2 k _ (G1 _ hy) b hb, he, he', e]
  · obtain ⟨hM, hN, -⟩ := hB1 (dict g).1
    obtain ⟨U1, -⟩ := GlobalTheory.T.frame_unit_correspondence D θ V r hr (X (dict g).1) x₀ hθ hM hN
    obtain ⟨γ, -, hfr, -⟩ := hB2 g
    obtain ⟨h, γ₁, hγ₁, hd, he⟩ := hP3 _ _ (U1 _ _ hfr)
    rw [he]
    exact (hF _ g h _ γ₁ hγ₁ rfl hd).symm
  · obtain ⟨G1, G2, -, -, -, -, G7⟩ := GlobalTheory.T.gramSchmidt_flagDomain_orthonormalFrames D.host.E r (X k)
    obtain ⟨y, hy, b, hb, rfl⟩ := G2 x hx
    rw [G7 (la k) (P k) y hy b hb (hP2 k y (G1 y hy) b hb)]
    obtain ⟨h, -, -, -, he⟩ := hP3 k y hy
    rw [he]
    exact hC h
end GlobalTheory.HolRead.Descent
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.automorphic_expansion_in_dictionary : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → Data D.host.E r) (dict : GA D V → Σ k, Frame (X k).Ψ r) (Kf : Subgroup (GA D V)) (x₀ : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (ψ : GA D V → ℂ), IsInfFam θ → BaseDict θ V hr X dict Kf x₀ → (∀ k, ∀ γ ∈ (X k).Γ, (X k).χ (la k) γ = 1) → (∀ γ ∈ GQ V, ∀ g, ψ (γ * g) = ψ g) → (∀ k ∈ Kf, ∀ g, ψ (g * k) = ψ g) → (∀ (k : Comp) (g : GA D V), ∃ Q : Frame (X k).Ψ r → ℂ, DifferentiableOn ℂ Q (X k).dom ∧ (∀ y ∈ (X k).dom, ∀ b ∈ Bor (X k).Ψ r, Q (rmul y b) = bchar (la k) b * Q y) ∧ ∀ u ∈ GinfC V, ∀ y, FrIs θ V hr (X k) x₀ u y → Q y = ψ (g * u)) → ∃ P : FDSec X, (∀ k, (X k).IsSec (la k) (P k)) ∧ (∀ g, ψ g = P (dict g).1 (dict g).2) ∧ ∀ C : ℝ, (∀ g, ‖ψ g‖ ≤ C) → ∀ k, ∀ y ∈ (X k).dom, (X k).pnorm (la k) (P k) y ≤ C := by
  first | exact @GlobalTheory.HolRead.Descent.descent | exact GlobalTheory.HolRead.Descent.descent | (intros; apply GlobalTheory.HolRead.Descent.descent <;> assumption)
end
section
open Complex ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.GramDeterminantReal ReciprocityTheory.ChartRestriction.G.FD.PositiveMinorUnits
  ReciprocityTheory.ChartRestriction.G.FD.MajorantFamilyNorms ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.FactorialDivisibilityBounds
noncomputable section
namespace GlobalTheory.SepCusp
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {r : ℕ} (X : Data E r)
theorem rfac_le_of_sep (e : X.Ψ → Fin r → ℂ) (he : X.IsIsoV e) {x : Frame X.Ψ r} (hx : x ∈ X.dom)
    (s : X.Ψ → ℂ) (hT : X.flowV e s x ∈ X.dom) (τ : X.Ψ) (la : Wt X.Ψ r) (hs : 0 ≤ (s τ).im)
    (hsep : ∀ a b : Fin r, (a : ℕ) < X.p0 → X.p0 ≤ (b : ℕ) → la τ a < la τ b) :
    rfac X la x (X.flowV e s x) τ ≤
      Real.exp (-(1 / 2) * Real.log (1 + (s τ).im / X.ttV e x τ)) := by
  rw [rfac_eq X e he hx s hT τ la]
  apply Real.exp_le_exp.mpr
  have hρ := rho_pos X e he hx s hT τ
  have hsg := hsg_of X hx τ
  have hb : 0 ≤ 2 * X.c τ * (s τ).im := by have := c_pos X τ; positivity
  have hp := X.p0_le
  set L : ℕ → ℝ := fun i => Real.log (rho X e s x τ i) with hLdef
  have hL0 : L 0 = 0 := by simp [L, rho, mN_zero]
  have hLr : L r = 0 := by
    simp [L, rho, mN_top (hG_of X τ) X.p0 (mat x τ) (hx τ).1 hsg (e τ) (he τ).1]
  have hup : ∀ k < X.p0, L k ≤ L (k + 1) := fun k hk => by
    apply Real.log_le_log (hρ k (by omega))
    simp only [rho]
    have := mN_up (hG_of X τ) X.p0 X.p0_le (mat x τ) hsg (e τ) (k + 1) hk k (Nat.le_succ k)
    nlinarith
  have hdown : ∀ k, X.p0 ≤ k → k < r → L (k + 1) ≤ L k := fun k hk hkr => by
    apply Real.log_le_log (hρ (k + 1) hkr)
    simp only [rho]
    have := mN_down (hG_of X τ) X.p0 (mat x τ) hsg (e τ) k hk (k + 1) (Nat.le_succ k) hkr
    nlinarith
  set a : ℕ → ℝ := fun k => if h : k < r then (la τ ⟨k, h⟩ : ℝ) / 2 else 0 with ha
  have hsum : ∑ i : Fin r, (la τ i : ℝ) / 2 *
      (Real.log (rho X e s x τ ((i : ℕ) + 1)) - Real.log (rho X e s x τ i)) =
      ∑ k ∈ Finset.range r, a k * (L (k + 1) - L k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => a k * (L (k + 1) - L k)) r]
    exact Finset.sum_congr rfl fun i _ => by simp only [a, L, dif_pos i.2]
  obtain ⟨M, hM1, hM2⟩ := exists_threshold X.p0 (la τ) hsep
  have hq : 1 + (s τ).im / X.ttV e x τ = rho X e s x τ X.p0 := by
    rw [Data.ttV, maj_eq X hx e τ (he τ).1, div_div_eq_mul_div, div_one]
    simp only [rho]
    ring
  rw [hsum, hq]
  refine sum_le_of_unimodal a L X.p0 r hp ((M : ℝ) / 2) hL0 hLr hup hdown (fun k hk => ?_)
    (fun k hk hkr => ?_)
  · have hkr : k < r := by omega
    have h1 : (la τ ⟨k, hkr⟩ : ℝ) ≤ M := by exact_mod_cast hM1 ⟨k, hkr⟩ hk
    simp only [a, dif_pos hkr]
    linarith
  · have h1 : (M : ℝ) + 1 ≤ la τ ⟨k, hkr⟩ := by exact_mod_cast hM2 ⟨k, hkr⟩ hk
    simp only [a, dif_pos hkr]
    linarith
end GlobalTheory.SepCusp
end
end
section
open Complex ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.GramDeterminantReal ReciprocityTheory.ChartRestriction.G.FD.PositiveMinorUnits
  ReciprocityTheory.ChartRestriction.G.FD.MajorantFamilyNorms ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.FactorialDivisibilityBounds
noncomputable section
namespace GlobalTheory.SepCusp
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {r : ℕ} (X : Data E r)
theorem mem_SS_of_sep_at (la : Wt X.Ψ r) (τ0 : X.Ψ) (P : Frame X.Ψ r → ℂ) (hP : X.IsBddSec la P)
    (hsep : ∀ a b : Fin r, (a : ℕ) < X.p0 → X.p0 ≤ (b : ℕ) → la τ0 a < la τ0 b) :
    P ∈ X.SS la := by
  classical
  refine ⟨hP, fun ξ hξ x hx => ?_⟩
  obtain ⟨C, hC⟩ := hP.2
  have hiso : X.IsIsoV (X.embV ξ) := fun τ =>
    ⟨by rw [show X.embV ξ τ = Data.emb τ.1 ξ from rfl, hermC_emb, hξ.2.1, map_zero],
      emb_ne_zero τ.1 hξ.2.2⟩
  set G := X.fj la ξ 0 P with hG
  have hGb : ∀ y ∈ X.dom, ‖G y‖ * X.nfac la y ≤ C := fun y hy =>
    FlowCoefficientBounds.fj_bound X la P C hC hξ 0 hy
  have hGd : DifferentiableOn ℂ G X.dom := CuspCoefficientFlow.fj_diffOn X la P hP hξ 0
  have hreal : ∀ s : X.Ψ → ℝ, G (X.flowV (X.embV ξ) (fun τ => (s τ : ℂ)) x) =
      cexp (4 * Real.pi * I * ∑ τ, (0 : X.Ψ → ℂ) τ * s τ) * G x := by
    intro s
    have := X.fj_flow_real la ξ hξ 0 P hP.1 ⟨C, hC⟩ x hx s
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul] at this ⊢
    exact this
  have hcx := holomorphic_periodicity_extension r X (X.embV ξ) hiso G hGd 0 x hx hreal
  by_contra hne
  have hN := FlowCoefficientBounds.nfac_pos X hx la
  have hA : 0 < ‖G x‖ * X.nfac la x := mul_pos (norm_pos_iff.mpr hne) hN
  have hmaj := maj_eq X hx (X.embV ξ) τ0 (hiso τ0).1
  have hmpos := mN_pos (hG_of X τ0) X.p0 X.p0_le (mat x τ0) (hx τ0).1 (hsg_of X hx τ0)
    (X.embV ξ τ0) (hiso τ0).1 (hiso τ0).2
  have htt : 0 < X.ttV (X.embV ξ) x τ0 := by
    rw [Data.ttV, hmaj]
    have := c_pos X τ0
    positivity
  set M : ℝ := |Real.log (C / (‖G x‖ * X.nfac la x))| + 1 with hM
  have hM0 : 0 < M := by positivity
  set t : ℝ := X.ttV (X.embV ξ) x τ0 * (Real.exp (2 * M) - 1) with ht
  have ht0 : 0 < t := mul_pos htt (by linarith [Real.add_one_lt_exp (show (2 * M) ≠ 0 by positivity)])
  let s : X.Ψ → ℂ := fun τ => if τ = τ0 then I * t else 0
  have hs0 : (s τ0).im = t := by simp [s]
  have hdom : X.flowV (X.embV ξ) s x ∈ X.dom := by
    refine (flowDomainCriterion_holds r X _ hiso x hx s).1.mpr fun τ => ?_
    by_cases h : τ = τ0
    · subst h
      rw [hs0]
      have : 0 < t / X.ttV (X.embV ξ) x τ := div_pos ht0 htt
      linarith
    · simp [s, h]
  have hq : 1 + (s τ0).im / X.ttV (X.embV ξ) x τ0 = Real.exp (2 * M) := by
    rw [hs0, ht, mul_div_cancel_left₀ _ htt.ne']
    ring
  have hratio : X.nfac la x / X.nfac la (X.flowV (X.embV ξ) s x) ≤ Real.exp (-M) := by
    rw [nfac_div, Finset.prod_eq_single τ0 (fun τ _ hτ => rfac_of_zero X _ hiso hx s hdom τ la
      (by simp [s, hτ])) (fun h => absurd (Finset.mem_univ τ0) h)]
    refine (rfac_le_of_sep X _ hiso hx s hdom τ0 la (by rw [hs0]; exact ht0.le) hsep).trans
      (le_of_eq ?_)
    rw [hq, Real.log_exp]
    congr 1
    ring
  have hNT := FlowCoefficientBounds.nfac_pos X hdom la
  have hGT : G (X.flowV (X.embV ξ) s x) = G x := by
    rw [hcx s hdom]
    simp
  have h1 : X.nfac la x ≤ X.nfac la (X.flowV (X.embV ξ) s x) * Real.exp (-M) := by
    rw [div_le_iff₀ hNT] at hratio
    rw [mul_comm]
    exact hratio
  have h2 : ‖G x‖ * X.nfac la x ≤ C * Real.exp (-M) := by
    calc ‖G x‖ * X.nfac la x ≤ ‖G x‖ * (X.nfac la (X.flowV (X.embV ξ) s x) * Real.exp (-M)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (‖G (X.flowV (X.embV ξ) s x)‖ * X.nfac la (X.flowV (X.embV ξ) s x)) *
          Real.exp (-M) := by rw [hGT]; ring
      _ ≤ C * Real.exp (-M) := mul_le_mul_of_nonneg_right (hGb _ hdom) (Real.exp_pos _).le
  rcases le_or_gt C 0 with hC0 | hC0
  · have : C * Real.exp (-M) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 (Real.exp_pos _).le
    linarith
  · have hlt : Real.log (C / (‖G x‖ * X.nfac la x)) < M := by
      have := le_abs_self (Real.log (C / (‖G x‖ * X.nfac la x)))
      linarith
    have h3 : C / (‖G x‖ * X.nfac la x) < Real.exp M := by
      rw [← Real.exp_log (div_pos hC0 hA)]
      exact Real.exp_lt_exp.mpr hlt
    have h4 : C * Real.exp (-M) < ‖G x‖ * X.nfac la x := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      rw [div_lt_iff₀ hA] at h3
      linarith
    linarith
end GlobalTheory.SepCusp
end
end
section
open Complex ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.GramDeterminantReal ReciprocityTheory.ChartRestriction.G.FD.PositiveMinorUnits
  ReciprocityTheory.ChartRestriction.G.FD.MajorantFamilyNorms ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.FactorialDivisibilityBounds
noncomputable section
namespace GlobalTheory.SepCusp
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {r : ℕ} (X : Data E r)
theorem mem_SS_of_sep (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (r : ℕ) (X : Data E r)
    (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ) (hP : X.IsBddSec la P)
    (hsep : ∀ (τ : X.Ψ) (a b : Fin r), (a : ℕ) < X.p0 → X.p0 ≤ (b : ℕ) → la τ a < la τ b) :
    P ∈ X.SS la := by
  obtain ⟨τ0⟩ := nonempty_type X
  exact mem_SS_of_sep_at X la τ0 P hP (hsep τ0)
end GlobalTheory.SepCusp
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.bounded_section_in_span_of_gap : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (la : ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r) (P : Frame X.Ψ r → ℂ), X.IsBddSec la P → (∀ (τ : X.Ψ) (a b : Fin r), (a : ℕ) < X.p0 → X.p0 ≤ (b : ℕ) → la τ a < la τ b) → P ∈ X.SS la := by
  first | exact @GlobalTheory.SepCusp.mem_SS_of_sep | exact GlobalTheory.SepCusp.mem_SS_of_sep | (intros; apply GlobalTheory.SepCusp.mem_SS_of_sep <;> assumption)
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolRead.AdExt
variable {D : D7} {θ : InfFam D} {V : HSp D}
theorem exists_extension (D : D7) (θ : InfFam D) (V : HSp D) (r : ℕ) (hr : V.rank = r) (X : Data D.host.E r)
    (x : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (w : D.what₂.Tau → Fin V.rank → ℤ)
    (la : ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r) (φ : GA D V → ℂ) (hθ : IsInfFam θ) (hM : ModelOf V hr X)
    (hx : NegFirst V X.p0 x)
    (hw : ∀ (ρ : D.what₂.Tau) (τ : X.Ψ), τ.1 = tauE D ρ → ∀ c : Fin V.rank, la τ (Fin.cast hr c) = w ρ c)
    (hφ : IsHolFor θ V x w φ) (g : GA D V) :
    ∃ Q : Frame X.Ψ r → ℂ, DifferentiableOn ℂ Q X.dom ∧
      (∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r, Q (rmul y b) = bchar la b * Q y) ∧
      ∀ u ∈ GinfC V, ∀ y, FrIs θ V hr X x u y → Q y = φ (g * u) := by
  obtain ⟨U1, U2, -, -, U5⟩ := GlobalTheory.T.frame_unit_correspondence D θ V r hr X x hθ hM hx
  subst hr
  have R : RealPoints θ V := (RealPts.realPoints D).2 θ hθ V
  let σ : D.what₂.Tau → X.Ψ := fun ρ => ⟨tauE D ρ, (hM.1 _).2 ⟨ρ, rfl⟩⟩
  have σinj : Function.Injective σ := fun a b h => RealPts.tauE_injective D (congrArg Subtype.val h)
  have σsurj : Function.Surjective σ := fun τ => by
    obtain ⟨ρ, h⟩ := (hM.1 τ.1).1 τ.2
    exact ⟨ρ, Subtype.ext h.symm⟩
  have hxu : ∀ ρ, IsUnit (x ρ).det := fun ρ => isUnit_det_of_sign (hx ρ)
  have frIs : ∀ u y, FrIs θ V rfl X x u y ↔ ∀ ρ, mat y (σ ρ) = infMat D.sp.cm.sig V.gram (θ ρ) u * x ρ := by
    intro u y
    constructor
    · intro h ρ
      rw [h ρ (σ ρ) rfl, archM_eq]; rfl
    · intro h ρ τ e
      obtain rfl : τ = σ ρ := Subtype.ext e
      rw [h ρ, archM_eq]; rfl
  have frMul : ∀ u y k b, FrIs θ V rfl X x u y →
      (∀ ρ, infMat D.sp.cm.sig V.gram (θ ρ) k = x ρ * mat b (σ ρ) * (x ρ)⁻¹) →
      FrIs θ V rfl X x (u * k) (rmul y b) := by
    intro u y k b h hk
    rw [frIs] at h ⊢
    intro ρ
    change mat y (σ ρ) * mat b (σ ρ) = _
    rw [h, R.2.2.2.1, hk]
    simp only [Matrix.mul_assoc]
    rw [nonsing_inv_mul _ (hxu ρ), Matrix.mul_one]
  let F : Frame X.Ψ V.rank → ℂ := fun y => if h : IsUnitFr X y then φ (g * (U2 y h).choose) else 0
  have hF : ∀ u ∈ GinfC V, ∀ y, FrIs θ V rfl X x u y → F y = φ (g * u) := by
    intro u hu y h
    have hy := U1 u y h
    simp only [F, dif_pos hy]
    rw [U5 _ (U2 y hy).choose_spec.1 u hu y (U2 y hy).choose_spec.2 h]
  obtain ⟨Q, Q1, Q2⟩ := GlobalTheory.T.exists_extension_torusEquivariant_orthonormalFrames _ _ X la F (by
    intro y hy t
    obtain ⟨u, hu, h⟩ := U2 y hy
    obtain ⟨k, hk, k1, k2⟩ := exists_torus R hx hφ (fun ρ => t (σ ρ)) Finset.univ
    refine (hF (u * k) (mul_mem hu hk) _ (frMul u y k _ h fun ρ => ?_)).trans ?_
    · rw [k1, if_pos (Finset.mem_univ _)]; rfl
    rw [hF u hu y h, ← mul_assoc, k2]
    congr 1
    unfold bchar
    refine Fintype.prod_bijective σ ⟨σinj, σsurj⟩ _ _ fun ρ => ?_
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [diagonal_apply_eq, ← hw ρ (σ ρ) rfl c, mul_assoc, Complex.exp_int_mul]
    rfl)
  have hQ : ∀ u ∈ GinfC V, ∀ y, FrIs θ V rfl X x u y → Q y = φ (g * u) := fun u hu y h => by
    rw [Q1 y (U1 u y h), hF u hu y h]
  refine ⟨Q, GlobalTheory.T.differentiableOn_frames_of_killedNilpotentDerivative _ _ X la Q Q2 fun y hy => ?_, Q2, hQ⟩
  obtain ⟨u, hu, h⟩ := U2 y hy
  have hs : DifferentiableAt ℝ (fun Y : LieN V => φ (g * u * expInf θ V Y)) 0 :=
    (((isSmoothInf_iff φ).1 ((smooth_iff R φ).1 hφ.1) (g * u)).differentiable (by simp)) 0
  let L : Frame X.Ψ V.rank →L[ℝ] LieN V := LinearMap.toContinuousLinearMap (toLie R x σ)
  have hL : ∀ Z, L Z = toLie R x σ Z := fun _ => rfl
  have hv : ∀ Z ∈ unitLie X, ∀ ρ, (toLie R x σ Z ρ).1 = x ρ * mat Z (σ ρ) * (x ρ)⁻¹ := fun Z hZ ρ => by
    rw [toLie_val, conjAt_unitLie R hx σ hZ]
    module
  have hI : ∀ Z ∈ unitLie X, toLie R x σ (Complex.I • Z) = 0 := fun Z hZ => funext fun ρ => Subtype.ext (by
    rw [toLie_I, conjAt_unitLie R hx σ hZ, sub_self, smul_zero]; rfl)
  have key : ∀ Z ∈ unitLie X, Q (rmul y (expFr Z)) = φ (g * u * expInf θ V (L Z)) := by
    intro Z hZ
    have he := isExpFam_expInf R (toLie R x σ Z)
    rw [mul_assoc]
    refine hQ _ (mul_mem hu he.1) _ (frMul u y _ _ h fun ρ => (he.2 ρ).trans ?_)
    refine (congrArg NormedSpace.exp (hv Z hZ ρ)).trans ?_
    rw [Matrix.exp_conj _ _ ((isUnit_iff_isUnit_det _).2 (hxu ρ))]
    rfl
  have h0 : (0 : Frame X.Ψ V.rank) ∈ unitLie X := fun τ => by
    have : mat (0 : Frame X.Ψ V.rank) τ = 0 := rfl
    simp [this]
  refine ⟨(fderiv ℝ (fun Y : LieN V => φ (g * u * expInf θ V Y)) 0).comp L, ?_, ?_⟩
  · have hs' : HasFDerivAt (fun Y : LieN V => φ (g * u * expInf θ V Y))
        (fderiv ℝ (fun Y : LieN V => φ (g * u * expInf θ V Y)) 0) (L 0) := by
      rw [map_zero]; exact hs.hasFDerivAt
    have h1 := hs'.comp (0 : Frame X.Ψ V.rank) L.hasFDerivAt
    exact h1.hasFDerivWithinAt.congr key (key 0 h0)
  · intro τ c d hcd Z hZ Z' hZ' e
    obtain ⟨ρ, rfl⟩ := σsurj τ
    have e1 : toLie R x σ Z = toLie R x σ (unitFr (σ ρ) c d) := by rw [← e, map_add, hI Z' hZ', add_zero]
    have e2 : toLie R x σ Z' = -toLie R x σ (Complex.I • unitFr (σ ρ) c d) := by
      rw [← e, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, map_add, hI Z hZ, map_neg, zero_add, neg_neg]
    have at1 : ∀ Y : LieN V, (∀ ρ', ρ' ≠ ρ → (Y ρ').1 = 0) → Y = atPlace V ρ ⟨(Y ρ).1, (Y ρ).2⟩ := by
      intro Y hY
      funext ρ'
      by_cases cc : ρ' = ρ
      · subst cc; simp only [atPlace, Pi.single_eq_same]; rfl
      · simp only [atPlace, Pi.single_eq_of_ne cc]; exact Subtype.ext (hY ρ' cc)
    have z : ∀ ρ', ρ' ≠ ρ → mat (unitFr (σ ρ) c d) (σ ρ') = 0 := fun ρ' cc => by
      rw [mat_unitFr, if_neg fun e => cc (σinj e)]
    have z' : mat (unitFr (σ ρ) c d) (σ ρ) = Matrix.single c d 1 := by rw [mat_unitFr, if_pos rfl]
    have hneg : ∀ (Y : LieN V) ρ', ((-Y) ρ').1 = -(Y ρ').1 := fun _ _ => rfl
    have a1 := at1 (toLie R x σ Z) fun ρ' cc => by rw [e1, toLie_val, z ρ' cc]; simp [conjAt]
    have a2 := at1 (toLie R x σ Z') fun ρ' cc => by rw [e2, hneg, toLie_I, z ρ' cc]; simp [conjAt]
    have hk := congrFun (hφ.2.1 ρ c d hcd) (g * u)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL, hL, a1, a2, fderiv_atPlace R _ hs,
      fderiv_atPlace R _ hs]
    have v1 : (toLie R x σ Z ρ).1 = (1 / 2 : ℂ) • (x ρ * Matrix.single c d 1 * (x ρ)⁻¹ +
        conjAt V ρ (x ρ * Matrix.single c d 1 * (x ρ)⁻¹)) := by rw [e1, toLie_val, z']
    have v2 : (toLie R x σ Z' ρ).1 = (1 / (2 * Complex.I) : ℂ) • (x ρ * Matrix.single c d 1 * (x ρ)⁻¹ -
        conjAt V ρ (x ρ * Matrix.single c d 1 * (x ρ)⁻¹)) := by
      rw [e2, hneg, toLie_I, z', ← neg_smul]
      congr 1
      field_simp
      simp
    change Rder θ V ρ (toLie R x σ Z ρ).1 φ _ + _ * Rder θ V ρ (toLie R x σ Z' ρ).1 φ _ = 0
    rw [v1, v2]
    exact hk
end GlobalTheory.HolRead.AdExt
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.holomorphic_form_frame_expansion : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (r : ℕ) (hr : V.rank = r) (X : Data D.host.E r) (x : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (w : D.what₂.Tau → Fin V.rank → ℤ) (la : ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r) (φ : GA D V → ℂ), IsInfFam θ → ModelOf V hr X → NegFirst V X.p0 x → (∀ (ρ : D.what₂.Tau) (τ : X.Ψ), τ.1 = tauE D ρ → ∀ c : Fin V.rank, la τ (Fin.cast hr c) = w ρ c) → IsHolFor θ V x w φ → ∀ g : GA D V, ∃ Q : Frame X.Ψ r → ℂ, DifferentiableOn ℂ Q X.dom ∧ (∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r, Q (rmul y b) = bchar la b * Q y) ∧ ∀ u ∈ GinfC V, ∀ y, FrIs θ V hr X x u y → Q y = φ (g * u) := by
  first | exact @GlobalTheory.HolRead.AdExt.exists_extension | exact GlobalTheory.HolRead.AdExt.exists_extension | (intros; apply GlobalTheory.HolRead.AdExt.exists_extension <;> assumption)
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolRead.ToHol
theorem exists_holCusp : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → Data D.host.E r) (dict : GA D V → Σ k, Frame (X k).Ψ r) (Kf : Subgroup (GA D V)) (x₀ : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (x : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (q : ℕ) (w : D.what₂.Tau → Fin V.rank → ℤ) (e : D.what₂.Tau → ℤ) (mu : GA D V → ℂ), IsInfFam θ → BaseDict θ V hr X dict Kf x₀ → Kf ≤ GfC V → (∀ k, (X k).p0 = q) → NegFirst V q x → (∀ g g', mu (g * g') = mu g * mu g') → (∀ g, ‖mu g‖ = 1) → (∀ γ ∈ GQ V, mu γ = 1) → (∀ k ∈ Kf, mu k = 1) → (∀ u ∈ GinfC V, mu u = ∏ ρ, (archM V (θ ρ) u).det ^ (-(e ρ))) → (∀ k (ρ : D.what₂.Tau) (τ : (X k).Ψ), τ.1 = tauE D ρ → ∀ c : Fin V.rank, la k τ (Fin.cast hr c) = w ρ c + e ρ) → (∀ k, ∀ γ ∈ (X k).Γ, (X k).χ (la k) γ = 1) → (∀ k (τ : (X k).Ψ) (a b : Fin r), (a : ℕ) < q → q ≤ (b : ℕ) → la k τ a < la k τ b) → ∃ a : GA D V, ∀ φ : GA D V → ℂ, IsHolFor θ V x w φ → (∀ γ ∈ GQ V, ∀ g, φ (γ * g) = φ g) → (∀ k ∈ Kf, ∀ g, φ (g * k) = φ g) → (∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C) → ∃ P : FDSec X, IsHolCusp X la P ∧ ∀ g, φ (g * a) = mu g * P (dict g).1 (dict g).2 := by
  intro D θ V r hr Comp X dict Kf x₀ la x q w e mu hθ hB hKf hq hx hmul hnorm hQ hK hinf hla hχ hsep
  have hx₀ : NegFirst V q x₀ := hq (dict 1).1 ▸ (hB.1 (dict 1).1).2.1
  have hdx : ∀ ρ, (x ρ).det ≠ 0 := fun ρ => det_ne_of_frame q _ _ (hx ρ)
  have hdx₀ : ∀ ρ, (x₀ ρ).det ≠ 0 := fun ρ => det_ne_of_frame q _ _ (hx₀ ρ)
  obtain ⟨a, ha, haM⟩ := (GlobalTheory.SmoothForms.RealPts.glue θ hθ V).2 (fun ρ => x₀ ρ * (x ρ)⁻¹)
    (fun ρ => unitary_of_frames _ _ _ (hdx ρ) ((hx₀ ρ).trans (hx ρ).symm))
  have haM' : ∀ ρ, archM V (θ ρ) a * x ρ = x₀ ρ := fun ρ => by
    have : archM V (θ ρ) a = x₀ ρ * (x ρ)⁻¹ := haM ρ
    rw [this, Matrix.mul_assoc, nonsing_inv_mul _ (hdx ρ).isUnit, Matrix.mul_one]
  have hcomm := (GlobalTheory.UnitarySplit.real_finite_split D V).2.1
  have hmu0 : ∀ g, mu g ≠ 0 := fun g h => by simpa [h] using hnorm g
  refine ⟨a, fun φ hφ hl hk ⟨C, hC⟩ => ?_⟩
  obtain ⟨P, hP, hPe, hPb⟩ := GlobalTheory.T.automorphic_expansion_in_dictionary D θ V r hr Comp X dict Kf x₀ la (fun g => φ (g * a) / mu g) hθ hB hχ
    (fun γ hγ g => by simp only [mul_assoc, hl γ hγ, hmul, hQ γ hγ, one_mul])
    (fun k hk' g => by
      simp only [hmul, hK k hk', mul_one]
      rw [mul_assoc, ← hcomm a ha k (hKf hk'), ← mul_assoc, hk k hk'])
    (fun k g => by
      have hM := (hB.1 k).1
      choose s hs using fun τ : (X k).Ψ => (hM.1 τ.1).1 τ.2
      have hsρ : ∀ (ρ : D.what₂.Tau) (τ : (X k).Ψ), τ.1 = tauE D ρ → s τ = ρ := fun ρ τ h =>
        GlobalTheory.SmoothForms.RealPts.tauE_injective D ((hs τ).symm.trans h)
      have hsb : Function.Bijective s := by
        refine ⟨fun τ τ' h => Subtype.ext (by rw [hs τ, hs τ', h]), fun ρ => ?_⟩
        exact ⟨⟨tauE D ρ, (hM.1 _).2 ⟨ρ, rfl⟩⟩, hsρ ρ _ rfl⟩
      obtain ⟨Q, hQd, hQb, hQe⟩ := GlobalTheory.T.holomorphic_form_frame_expansion D θ V r hr (X k) x w (fun τ i => la k τ i - e (s τ)) φ hθ hM
        ((hq k).symm ▸ hx) (fun ρ τ h c => by simp only [hla k ρ τ h c, hsρ ρ τ h, add_sub_cancel_right]) hφ g
      refine ⟨fun y => Q y * (∏ τ, (mat y τ).det ^ e (s τ)) * ((mu g)⁻¹ * ∏ τ, (x₀ (s τ)).det ^ (-e (s τ))), ?_, ?_, ?_⟩
      · refine DifferentiableOn.mul_const (hQd.mul ?_) _
        intro y hy
        refine DifferentiableAt.differentiableWithinAt ?_
        exact (HasFDerivAt.finset_prod (u := Finset.univ) (g := fun τ (y : Frame (X k).Ψ r) => (mat y τ).det ^ e (s τ))
          fun τ _ => (((differentiable_det τ) y).zpow (Or.inl (hy τ).1)).hasFDerivAt).differentiableAt
      · intro y hy b hb
        have hm : ∀ τ, mat (rmul y b) τ = mat y τ * mat b τ := fun τ => rfl
        simp only [hQb y hy b hb, hm, det_mul, mul_zpow, Finset.prod_mul_distrib]
        rw [bchar_shift (la k) (fun τ => e (s τ)) b hb]
        ring
      · intro u hu y hy
        have hy' : FrIs θ V hr (X k) x (u * a) y := fun ρ τ h => by
          rw [hy ρ τ h, archM_mul', Matrix.mul_assoc, haM']
        have hd : ∀ τ, (mat y τ).det = (archM V (θ (s τ)) u).det * (x₀ (s τ)).det := fun τ => by
          rw [hy (s τ) τ (hs τ), det_reindex_self, det_mul]
        have hu' : mu u = ∏ τ, (archM V (θ (s τ)) u).det ^ (-(e (s τ))) := by
          rw [hinf u hu]
          exact (hsb.prod_comp fun ρ => (archM V (θ ρ) u).det ^ (-(e ρ))).symm
        have h1 : (∏ τ, (x₀ (s τ)).det ^ e (s τ)) * ∏ τ, (x₀ (s τ)).det ^ (-e (s τ)) = 1 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun τ _ => by rw [← zpow_add₀ (hdx₀ _), add_neg_cancel, zpow_zero]
        have h2 : (∏ τ, (archM V (θ (s τ)) u).det ^ e (s τ)) = (mu u)⁻¹ := by
          rw [hu', ← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun τ _ => by rw [_root_.zpow_neg, inv_inv]
        simp only [hQe (u * a) (mul_mem hu ha) y hy', hd, mul_zpow, Finset.prod_mul_distrib, h2, hmul, mul_assoc g u a]
        rw [div_eq_mul_inv, mul_inv]
        linear_combination (φ (g * (u * a)) * (mu u)⁻¹ * (mu g)⁻¹) * h1)
  refine ⟨P, fun k => ?_, fun g => ?_⟩
  · refine GlobalTheory.T.bounded_section_in_span_of_gap _ r (X k) (la k) (P k) ⟨hP k, C, hPb C (fun g => ?_) k⟩ ?_
    · simpa only [norm_div, hnorm, div_one] using hC _
    · intro τ a b h1 h2
      rw [hq k] at h1 h2
      exact hsep k τ a b h1 h2
  · rw [← hPe g]
    field_simp [hmu0 g]
end GlobalTheory.HolRead.ToHol
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → Data D.host.E r) (dict : GA D V → Σ k, Frame (X k).Ψ r) (Kf : Subgroup (GA D V)) (x₀ : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (x : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (q : ℕ) (w : D.what₂.Tau → Fin V.rank → ℤ) (e : D.what₂.Tau → ℤ) (mu : GA D V → ℂ), IsInfFam θ → BaseDict θ V hr X dict Kf x₀ → Kf ≤ GfC V → (∀ k, (X k).p0 = q) → NegFirst V q x → (∀ g g', mu (g * g') = mu g * mu g') → (∀ g, ‖mu g‖ = 1) → (∀ γ ∈ GQ V, mu γ = 1) → (∀ k ∈ Kf, mu k = 1) → (∀ u ∈ GinfC V, mu u = ∏ ρ, (archM V (θ ρ) u).det ^ (-(e ρ))) → (∀ k (ρ : D.what₂.Tau) (τ : (X k).Ψ), τ.1 = tauE D ρ → ∀ c : Fin V.rank, la k τ (Fin.cast hr c) = w ρ c + e ρ) → (∀ k, ∀ γ ∈ (X k).Γ, (X k).χ (la k) γ = 1) → (∀ k (τ : (X k).Ψ) (a b : Fin r), (a : ℕ) < q → q ≤ (b : ℕ) → la k τ a < la k τ b) → ∃ a : GA D V, ∀ φ : GA D V → ℂ, IsHolFor θ V x w φ → (∀ γ ∈ GQ V, ∀ g, φ (γ * g) = φ g) → (∀ k ∈ Kf, ∀ g, φ (g * k) = φ g) → (∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C) → ∃ P : FDSec X, IsHolCusp X la P ∧ ∀ g, φ (g * a) = mu g * P (dict g).1 (dict g).2 := by
  first | exact @GlobalTheory.HolRead.ToHol.exists_holCusp | exact GlobalTheory.HolRead.ToHol.exists_holCusp | (intros; apply GlobalTheory.HolRead.ToHol.exists_holCusp <;> assumption)
