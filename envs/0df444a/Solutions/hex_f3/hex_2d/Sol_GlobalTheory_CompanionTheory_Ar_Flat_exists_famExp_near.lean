-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.exists_famExp_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:42:15.766982+00:00
-- url     : https://prove2.me/submissions/0a3bfaaa-0dd0-428d-ba3e-cb0be4a00ae0

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_8f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalHolomorphicExponentialChartStatement
import Definitions.hex_2d.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormPeriodDeterminantStatement
import Definitions.hex_b0.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealSheafComapIdealAffineOpenOfIsAffine
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToOfComponents
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_38.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFamilyExponentialLocally
import Theorems.hex_8f.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_isHolTo_precomp
import Theorems.hex_4b.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_exists_family_inverse
import Theorems.hex_80.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_family_inverse_slices
import Theorems.hex_9b.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_chartMul_law
import Theorems.hex_a1.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_famExp_of_inverse
import Theorems.hex_73.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocalLog_iter_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_bb.hex_a3.Thm_GlobalTheory_T_holomorphic_group_law_germ
import Theorems.hex_ee.hex_85.Thm_GlobalTheory_T_local_holomorphic_exponential_chart
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Flat.LocalLog.iter_zero
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open ExpLoc
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (g n : ℕ) (M : LieModel G (𝟙 (Sp R)) (Fin g → R)) (B : Set (Fin n → ℂ)) (ψ : (Fin n → ℂ) → (R →+* ℂ)), Smooth G.hom → IsHolPts B ψ → ∀ b₀ ∈ B, ∃ ε : ℝ, 0 < ε ∧ ball b₀ ε ⊆ B ∧ Nonempty (FamExp G M (ball b₀ ε) ψ) := by
  intro R _ G _ _ g n M B ψ hsm hψ b₀ hb₀
  obtain ⟨V, t, N, f, ε, Ψ, hε, hsub, hΨ, hfib, δ, hδ, hret⟩ := GlobalTheory.T.local_holomorphic_exponential_chart R G g n M B ψ hsm hψ b₀ hb₀
  have hone : ∀ b ∈ ball b₀ ε, Ψ b 0 = 1 := fun b hb => (hfib b hb).1
  have hder := fun b hb => (hfib b hb).2.1
  have hV : ∀ b ∈ ball b₀ ε, ∀ z ∈ ball (0 : Fin g → ℂ) ε, ⊤ ≤ (Ψ b z).left ⁻¹ᵁ V :=
    fun b hb z hz => ((hfib b hb).2.2 z hz).1
  have ht : ∀ b ∈ ball b₀ ε, ∀ z ∈ ball (0 : Fin g → ℂ) ε, coord V t (Ψ b z) = z :=
    fun b hb z hz => funext ((hfib b hb).2.2 z hz).2
  have hret' : ∀ b ∈ ball b₀ δ, ∀ x : Over.mk (spMap (ψ b)) ⟶ G, ⊤ ≤ x.left ⁻¹ᵁ V →
      (∀ j, ‖valAt' x.left V (f j) - valAt' (Ψ b₀ 0).left V (f j)‖ < δ) →
      coord V t x ∈ ball (0 : Fin g → ℂ) ε ∧ x = Ψ b (coord V t x) := hret
  obtain ⟨hman, hm0, hK, hunit, hcomm, hassoc⟩ := chartMul_law (f := f) hε hδ hΨ hone hV ht hret'
  obtain ⟨L, hLan, hL0, hLadd⟩ := GlobalTheory.T.holomorphic_group_law_germ n g b₀ (chartMul V t Ψ) hman hunit hcomm hassoc
  obtain ⟨Λ, hΛan, hLΛ, hΛL⟩ := exists_family_inverse b₀ L hLan hL0
  have hsl := family_inverse_slices b₀ L Λ hΛan hL0 hLΛ hΛL
  have hΛ0 : Λ (b₀, 0) = 0 := hsl.self_of_nhds.1
  have hmc : Tendsto (fun w : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) => ((w.1, chartMul V t Ψ w) : (Fin n → ℂ) × (Fin g → ℂ)))
      (𝓝 (b₀, 0, 0)) (𝓝 (b₀, 0)) := by
    have h1 : ContinuousAt (fun w : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) => ((w.1, chartMul V t Ψ w) : (Fin n → ℂ) × (Fin g → ℂ))) (b₀, 0, 0) :=
      continuousAt_fst.prodMk hman.continuousAt
    have h2 := h1.tendsto
    simp only [hm0] at h2
    exact h2
  have hF : ∀ᶠ w in 𝓝 ((b₀, 0, 0) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)),
      Ψ w.1 w.2.1 * Ψ w.1 w.2.2 = Ψ w.1 (chartMul V t Ψ w) ∧
      L (w.1, chartMul V t Ψ w) = L (w.1, w.2.1) + L (w.1, w.2.2) ∧
      Λ (w.1, L (w.1, chartMul V t Ψ w)) = chartMul V t Ψ w := by
    filter_upwards [hK, hLadd, hmc.eventually hΛL] with w h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r₁, hr₁, hF'⟩ := Metric.eventually_nhds_iff_ball.1 hF
  have hclose : ∀ᶠ b in 𝓝 b₀, ∀ j, ‖valAt' (Ψ b 0).left V (f j) - valAt' (Ψ b₀ 0).left V (f j)‖ < δ := by
    have hs : IsHolTo (ball b₀ ε) (fun b => (Ψ b 0).left) :=
      isHolTo_precomp hΨ isOpen_ball (φ := fun b => (b, 0)) (by fun_prop) fun b hb => ⟨hb, mem_ball_self hε⟩
    refine eventually_all.2 fun j => ?_
    have hc : ContinuousAt (fun b => valAt' (Ψ b 0).left V (f j)) b₀ :=
      ((hs V (f j)).2.differentiableAt
        ((hs V (f j)).1.mem_nhds ⟨mem_ball_self hε, hV b₀ (mem_ball_self hε) 0 (mem_ball_self hε)⟩)).continuousAt
    have h2 := (Metric.tendsto_nhds.1 hc.tendsto) δ hδ
    filter_upwards [h2] with b hb
    simpa [dist_eq_norm] using hb
  have hfst : Tendsto (fun p : (Fin n → ℂ) × (Fin g → ℂ) => p.1) (𝓝 (b₀, 0)) (𝓝 b₀) := continuous_fst.tendsto (b₀, 0)
  have hΛt : Tendsto Λ (𝓝 (b₀, 0)) (𝓝 0) := by
    have := hΛan.continuousAt.tendsto
    rwa [hΛ0] at this
  have hE : ∀ᶠ p in 𝓝 ((b₀, 0) : (Fin n → ℂ) × (Fin g → ℂ)),
      Λ p ∈ ball (0 : Fin g → ℂ) ε ∧ Λ p ∈ ball (0 : Fin g → ℂ) r₁ ∧ L (p.1, Λ p) = p.2 ∧ Λ (p.1, L p) = p.2 ∧
      AnalyticAt ℂ Λ p ∧ AnalyticAt ℂ L p ∧ p.1 ∈ ball b₀ r₁ ∧
      (L (p.1, 0) = 0 ∧ Λ (p.1, 0) = 0 ∧ HasFDerivAt (fun z => Λ (p.1, z)) (ContinuousLinearMap.id ℂ (Fin g → ℂ)) 0 ∧
        ∀ j, ‖valAt' (Ψ p.1 0).left V (f j) - valAt' (Ψ b₀ 0).left V (f j)‖ < δ) := by
    filter_upwards [hΛt.eventually (ball_mem_nhds _ hε), hΛt.eventually (ball_mem_nhds _ hr₁), hLΛ, hΛL,
      hΛan.eventually_analyticAt, hLan.eventually_analyticAt, hfst.eventually (ball_mem_nhds _ hr₁),
      hfst.eventually hL0, hfst.eventually hsl, hfst.eventually hclose] with p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8.1, h9.1, h9.2, h10⟩
  obtain ⟨ρ₀, hρ₀, hE'⟩ := Metric.eventually_nhds_iff_ball.1 hE
  have hmem : ∀ (ρ : ℝ), ρ ≤ ρ₀ → ∀ b ∈ ball b₀ ρ, ∀ z ∈ ball (0 : Fin g → ℂ) ρ,
      ((b, z) : (Fin n → ℂ) × (Fin g → ℂ)) ∈ ball ((b₀, 0) : (Fin n → ℂ) × (Fin g → ℂ)) ρ₀ := by
    intro ρ hρ b hb z hz
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball hρ hb, ball_subset_ball hρ hz⟩
  set ρ : ℝ := min ρ₀ (min ε δ) with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min hε hδ)
  have hρ₀' : ρ ≤ ρ₀ := min_le_left _ _
  have hρε : ρ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, hρ, (ball_subset_ball hρε).trans hsub, ?_⟩
  refine famExp_of_inverse (f := f) M hρ hρε hρδ hΨ hder hV ht hret' L Λ ?_ ?_ ?_
  · intro b hb z hz
    obtain ⟨h1, -, h3, h4, h5, h6, -⟩ := hE' _ (hmem ρ hρ₀' b hb z hz)
    exact ⟨h1, h3, h4, h5, h6⟩
  · intro b hb
    exact (hE' _ (hmem ρ hρ₀' b hb 0 (mem_ball_self hρ))).2.2.2.2.2.2.2
  · intro b hb z hz w hw hzw
    obtain ⟨-, hs, hs1, -, -, -, hbr, -⟩ := hE' _ (hmem ρ hρ₀' b hb z hz)
    obtain ⟨-, hs', hs1', -, -, -, -, -⟩ := hE' _ (hmem ρ hρ₀' b hb w hw)
    have hin : ((b, Λ (b, z), Λ (b, w)) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)) ∈
        ball ((b₀, 0, 0) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)) r₁ := by
      rw [← ball_prod_same, ← ball_prod_same]
      exact ⟨hbr, hs, hs'⟩
    obtain ⟨h1, h2, h3⟩ := hF' _ hin
    have h1' : Ψ b (Λ (b, z)) * Ψ b (Λ (b, w)) = Ψ b (chartMul V t Ψ (b, Λ (b, z), Λ (b, w))) := h1
    have h2' : L (b, chartMul V t Ψ (b, Λ (b, z), Λ (b, w))) = z + w := by
      have e1 : L (b, Λ (b, z)) = z := hs1
      have e2 : L (b, Λ (b, w)) = w := hs1'
      have := h2
      simp only [e1, e2] at this
      exact this
    have h3' : Λ (b, L (b, chartMul V t Ψ (b, Λ (b, z), Λ (b, w)))) = chartMul V t Ψ (b, Λ (b, z), Λ (b, w)) := h3
    rw [h2'] at h3'
    rw [h3', h1']
end GlobalTheory.CompanionTheory.Ar.Flat
