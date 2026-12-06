-- Prove2me | solution 1 for GlobalTheory.T.average_rational_vector_count_ball_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:06:57.300597+00:00
-- url     : https://prove2.me/submissions/a163512c-a23c-4c76-8737-92aac1e04e1e

import Mathlib
import Definitions.hex_d6.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilArchimedeanDensity
import Definitions.hex_b5.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaIntegralOverCoordinatesStatement
import Definitions.hex_43.hex_97.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussQ
import Definitions.hex_a2.hex_63.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaMeasureNonzeroVectorsBoundStatement
import Definitions.hex_2e.hex_0c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteComponentCoordinatesActionStatement
import Definitions.hex_e0.hex_6c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdelicLatticeMembershipIffStatement
import Definitions.hex_43.hex_97.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_MeasurableFiniteLevelLatticeSetStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_59.hex_4f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilArchimedeanDensityStatement
import Theorems.hex_57.hex_d8.Thm_GlobalTheory_CompanionTheory_SW_BB_CountHyp_ofF_ne_zero_iff
import Theorems.hex_44.hex_a6.Thm_GlobalTheory_CompanionTheory_SW_BB_CountHyp_real_bound
import Theorems.hex_7d.hex_76.Thm_GlobalTheory_CompanionTheory_SW_BB_CountHyp_size_le
import Theorems.hex_0c.hex_d8.Thm_GlobalTheory_T_adelic_tuple_projections
import Theorems.hex_c2.hex_09.Thm_GlobalTheory_T_finite_adelic_lattice_membership_iff
import Theorems.hex_02.hex_51.Thm_GlobalTheory_T_infinite_component_coordinates_action
import Theorems.hex_bf.hex_8a.Thm_GlobalTheory_T_measurable_finite_level_lattice_set
import Theorems.hex_3a.hex_c5.Thm_GlobalTheory_T_theta_integral_over_coordinates
import Theorems.hex_9f.hex_0a.Thm_GlobalTheory_T_theta_measure_nonzero_vectors_bound
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BB NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
namespace GlobalTheory.CompanionTheory.SW.BB.CountHyp
theorem main_bound : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → 3 ≤ M → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (ρ : InfinitePlace F → (F →+* ℝ)) (e : Ainf F ≃+* (InfinitePlace F → ℝ)), IsHomeomorph e → (∀ x w, e (algebraMap F (Ainf F) x) w = ρ w x) → (∀ y w, |e y w| = ‖y w‖) → ∀ (μ : Measure (HA (AF F) σ J)) (𝓕 : Set (HA (AF F) σ J)), IsHaarH F E σ M J μ → IsFDH F E σ M J μ 𝓕 → ∀ N : ℕ, 0 < N → ∃ C : ℝ, ∀ R : ℝ, 0 < R → ∫⁻ ω, ∑' x : {x : Fin M × Fin d → F // x ≠ 0}, Set.indicator {x : Fin M × Fin d → F | (∀ i v, ((N : Af F) * (gfin σ J b ω *ᵥ fun j => algebraMap F (Af F) (x j)) i) v ∈ v.adicCompletionIntegers F) ∧ ∀ w, ‖ginf e σ J b ω w *ᵥ fun j => ρ w (x j)‖ ≤ R} (fun _ => (1 : ℝ≥0∞)) x.1 ∂(prH μ 𝓕) ≤ ENNReal.ofReal (C * (R ^ (Module.finrank ℚ F * M) + R ^ (2 * Module.finrank ℚ F * M))) := by
  intro F E _ _ _ _ _ σ hCM M J hJ hM d b ρ e hom hρ he μ 𝓕 hμ hF N hN
  obtain ⟨C₀, hC₀⟩ := GlobalTheory.T.theta_measure_nonzero_vectors_bound F E σ hCM M J hJ hM d b μ 𝓕 hμ hF N hN
  set c : ℕ := M * d * Fintype.card (InfinitePlace F) + 1 with hc
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by
    have : 1 ≤ c := by omega
    exact_mod_cast this
  set a := Module.finrank ℚ F * M with ha
  set a2 := 2 * Module.finrank ℚ F * M with ha2
  refine ⟨|C₀| * ((c : ℝ) ^ a + (c : ℝ) ^ a2), fun R hR => ?_⟩

  set S : Set (Fin 1 → Fin M → AF F ⊗[F] E) :=
    {X | (∀ v, (fun a i => (N : Fv F v ⊗[F] E) * projV v (projFin X) a i) ∈ latV b v) ∧
      sizeTup b (projInf X) ≤ c * R} with hS
  have hmeasSize : Measurable fun X : Fin 1 → Fin M → AF F ⊗[F] E => sizeTup b (projInf X) := by
    obtain ⟨hp, -, -, -, -, -, -, -, hs⟩ := GlobalTheory.T.adelic_tuple_projections F E σ hCM d b 1 1
    have hcont : Continuous fun y : AF F ⊗[F] E =>
        sizeInf b (Algebra.TensorProduct.map (fstA F) (AlgHom.id F E) y) := by
      have h := hs.comp (hp.comp (continuous_pi fun _ : Fin 1 => continuous_pi fun _ : Fin 1 =>
        (continuous_id : Continuous fun y : AF F ⊗[F] E => y)))
      simpa [Function.comp_def, sizeTup, projInf] using h
    haveI : BorelSpace (AF F ⊗[F] E) := ⟨rfl⟩
    have hm := hcont.measurable
    unfold sizeTup projInf
    refine Finset.measurable_sum _ fun p _ => Finset.measurable_sum _ fun i _ => ?_
    exact hm.comp ((measurable_pi_apply i).comp (measurable_pi_apply p))
  have hmeasS : MeasurableSet S :=
    (GlobalTheory.T.measurable_finite_level_lattice_set F E σ hCM d M b N).inter (measurableSet_le hmeasSize measurable_const)
  have hpull := GlobalTheory.T.theta_integral_over_coordinates F E σ hCM M J hJ d b μ 𝓕 hμ hF
    {x : Fin M × Fin d → F | x ≠ 0} {X : Fin 1 → Fin M → E | X ≠ 0}
    (fun x => ofF_ne_zero_iff b x) (S.indicator fun _ => (1 : ℝ≥0∞))
    (measurable_const.indicator hmeasS)
  rw [lintegral_indicator_const hmeasS, one_mul] at hpull
  have hpt : ∀ (ω : HA (AF F) σ J) (x : {x : Fin M × Fin d → F // x ≠ 0}),
      Set.indicator {x : Fin M × Fin d → F | (∀ i v, ((N : Af F) * (gfin σ J b ω *ᵥ fun j => algebraMap F (Af F) (x j)) i) v ∈ v.adicCompletionIntegers F) ∧ ∀ w, ‖ginf e σ J b ω w *ᵥ fun j => ρ w (x j)‖ ≤ R} (fun _ => (1 : ℝ≥0∞)) x.1 ≤
      S.indicator (fun _ => (1 : ℝ≥0∞)) (actW (AF F) σ J ω⁻¹ (ratTup (AF F) (ofF b x.1))) := by
    intro ω x
    by_cases hA : x.1 ∈ {x : Fin M × Fin d → F | (∀ i v, ((N : Af F) * (gfin σ J b ω *ᵥ fun j => algebraMap F (Af F) (x j)) i) v ∈ v.adicCompletionIntegers F) ∧ ∀ w, ‖ginf e σ J b ω w *ᵥ fun j => ρ w (x j)‖ ≤ R}
    · obtain ⟨h1, h2⟩ := GlobalTheory.T.infinite_component_coordinates_action F E σ hCM M J hJ d b ρ e hρ ω x.1
      have hY : actW (AF F) σ J ω⁻¹ (ratTup (AF F) (ofF b x.1)) ∈ S := by
        refine ⟨(GlobalTheory.T.finite_adelic_lattice_membership_iff F E d M b N _).2 ?_, size_le b e he _ hR fun w => ?_⟩
        · rw [h2]
          exact hA.1
        · rw [h1 w]
          exact hA.2 w
      rw [Set.indicator_of_mem hA, Set.indicator_of_mem hY]
    · rw [Set.indicator_of_notMem hA]
      exact bot_le
  calc _ ≤ ∫⁻ ω, ∑' x : {x : Fin M × Fin d → F // x ≠ 0},
        S.indicator (fun _ => (1 : ℝ≥0∞)) (actW (AF F) σ J ω⁻¹ (ratTup (AF F) (ofF b x.1))) ∂(prH μ 𝓕) :=
        lintegral_mono fun ω => ENNReal.tsum_le_tsum fun x => hpt ω x
    _ = thetaMeas σ J μ 𝓕 {X : Fin 1 → Fin M → E | X ≠ 0} S := hpull.symm
    _ ≤ ENNReal.ofReal (C₀ * (((c : ℝ) * R) ^ a + ((c : ℝ) * R) ^ a2)) :=
        hC₀ ((c : ℝ) * R) (mul_pos (by linarith) hR)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (real_bound hc1 hR a a2)
end GlobalTheory.CompanionTheory.SW.BB.CountHyp
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BB NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → 3 ≤ M → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (ρ : InfinitePlace F → (F →+* ℝ)) (e : Ainf F ≃+* (InfinitePlace F → ℝ)), IsHomeomorph e → (∀ x w, e (algebraMap F (Ainf F) x) w = ρ w x) → (∀ y w, |e y w| = ‖y w‖) → ∀ (μ : Measure (HA (AF F) σ J)) (𝓕 : Set (HA (AF F) σ J)), IsHaarH F E σ M J μ → IsFDH F E σ M J μ 𝓕 → ∀ N : ℕ, 0 < N → ∃ C : ℝ, ∀ R : ℝ, 0 < R → ∫⁻ ω, ∑' x : {x : Fin M × Fin d → F // x ≠ 0}, Set.indicator {x : Fin M × Fin d → F | (∀ i v, ((N : Af F) * (gfin σ J b ω *ᵥ fun j => algebraMap F (Af F) (x j)) i) v ∈ v.adicCompletionIntegers F) ∧ ∀ w, ‖ginf e σ J b ω w *ᵥ fun j => ρ w (x j)‖ ≤ R} (fun _ => (1 : ℝ≥0∞)) x.1 ∂(prH μ 𝓕) ≤ ENNReal.ofReal (C * (R ^ (Module.finrank ℚ F * M) + R ^ (2 * Module.finrank ℚ F * M))) := by
  first | exact @GlobalTheory.CompanionTheory.SW.BB.CountHyp.main_bound | exact GlobalTheory.CompanionTheory.SW.BB.CountHyp.main_bound | (intros; apply GlobalTheory.CompanionTheory.SW.BB.CountHyp.main_bound <;> assumption)
