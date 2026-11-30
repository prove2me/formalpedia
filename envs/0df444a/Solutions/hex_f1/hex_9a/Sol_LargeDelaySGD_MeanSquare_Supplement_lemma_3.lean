-- Prove2me | solution 1 for LargeDelaySGD.MeanSquare.Supplement.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:22:35.317217+00:00
-- url     : https://prove2.me/submissions/20a2fb80-2190-4e30-b380-3c5982c44686

import Mathlib
import Definitions.hex_f5.hex_46.Def_LargeDelaySGD_MeanSquare_Model
import Definitions.hex_aa.hex_2a.Def_SolodovSvaiterVI_Alg21_projOnto
import Definitions.hex_04.hex_f0.Def_LargeDelaySGD_MeanSquare_Supplement_Constrained

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

open LargeDelaySGD
open LargeDelaySGD.MeanSquare
open LargeDelaySGD.MeanSquare.Supplement

theorem solution {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (hXc : IsCompact X) (hXcv : Convex ℝ X) (hXne : X.Nonempty)
    (hA1 : ConstrainedAssumption1 F μ X) :
    (∀ y : EuclideanSpace ℝ (Fin d),
      0 ≤ energy X (solutionSet F μ X) y ∧
        (energy X (solutionSet F μ X) y = 0 ↔ proj X y ∈ solutionSet F μ X)) ∧
    ∀ ys : ℕ → EuclideanSpace ℝ (Fin d),
      Tendsto (fun n => energy X (solutionSet F μ X) (ys n)) atTop (𝓝 0) →
        Tendsto (fun n => Metric.infDist (proj X (ys n)) (solutionSet F μ X)) atTop (𝓝 0) := by
          classical
          have hproj : ∀ y, proj X y ∈ X ∧ ∀ w ∈ X, inner ℝ (y - proj X y) (w - proj X y) ≤ 0 := by
            intro y
            have hex : ∃ p ∈ X, ∀ w ∈ X, ‖y - p‖ ≤ ‖y - w‖ := by
              obtain ⟨p, hp, hmin⟩ := hXc.exists_isMinOn hXne
                (continuous_const.sub continuous_id).norm.continuousOn
              exact ⟨p, hp, fun w hw => hmin hw⟩
            have hspec : proj X y ∈ X ∧ ∀ w ∈ X, ‖y - proj X y‖ ≤ ‖y - w‖ := by
              show SolodovSvaiterVI.Alg21.projOnto X y ∈ X ∧ ∀ w ∈ X, ‖y - SolodovSvaiterVI.Alg21.projOnto X y‖ ≤ ‖y - w‖
              unfold SolodovSvaiterVI.Alg21.projOnto
              rw [dif_pos hex]
              exact Classical.choose_spec hex
            refine ⟨hspec.1, ?_⟩
            rw [← norm_eq_iInf_iff_real_inner_le_zero hXcv hspec.1]
            have : Nonempty X := ⟨⟨_, hspec.1⟩⟩
            apply le_antisymm
            · exact le_ciInf fun w => hspec.2 w w.2
            · exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨_, hspec.1⟩ : X)
          have hEA : ∀ y, ∀ xs ∈ X, ‖proj X y - xs‖ ^ 2 ≤ energyAt X xs y := by
            intro y xs hxs
            have h1 := (hproj y).2 xs hxs
            unfold energyAt
            set p := proj X y
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
            simp only [inner_sub_left, inner_sub_right, real_inner_comm] at h1 ⊢
            linarith
          have hEA0 : ∀ y, energyAt X (proj X y) y = 0 := by
            intro y; simp [energyAt]
          have hcont : ContinuousOn (objective F μ) X := by
            obtain ⟨B, hB⟩ := hA1.second_moment
            have hC : ∀ w ∈ X, ∫⁻ ξ, ‖stochGrad F w ξ‖ₑ ∂μ ≤ ENNReal.ofReal ((1 + B) / 2) := by
              intro w hw
              have hm := hA1.memLp w hw
              have hi2 : Integrable (fun ξ => ‖stochGrad F w ξ‖ ^ 2) μ :=
                (memLp_two_iff_integrable_sq_norm hm.1).1 hm
              calc ∫⁻ ξ, ‖stochGrad F w ξ‖ₑ ∂μ
                  ≤ ∫⁻ ξ, ENNReal.ofReal ((1 + ‖stochGrad F w ξ‖ ^ 2) / 2) ∂μ := by
                    apply lintegral_mono; intro ξ
                    dsimp only
                    rw [← ofReal_norm]
                    apply ENNReal.ofReal_le_ofReal
                    nlinarith [sq_nonneg (‖stochGrad F w ξ‖ - 1)]
                _ = ENNReal.ofReal (∫ ξ, (1 + ‖stochGrad F w ξ‖ ^ 2) / 2 ∂μ) := by
                    rw [ofReal_integral_eq_lintegral_ofReal]
                    · exact ((integrable_const 1).add hi2).div_const 2
                    · exact Filter.Eventually.of_forall fun ξ => by positivity
                _ ≤ ENNReal.ofReal ((1 + B) / 2) := by
                    apply ENNReal.ofReal_le_ofReal
                    rw [integral_div, integral_add (integrable_const 1) hi2]
                    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
                    linarith [hB w hw]
            have hLip : ∀ x ∈ X, ∀ z ∈ X, ‖objective F μ x - objective F μ z‖ₑ ≤
                ENNReal.ofReal ((1 + B) / 2) * ‖x - z‖ₑ := by
              intro x hx z hz
              let ℓ : ℝ → EuclideanSpace ℝ (Fin d) := fun t =>
                z + ((Set.projIcc (0:ℝ) 1 zero_le_one t : ℝ)) • (x - z)
              have hℓX : ∀ t, ℓ t ∈ X := fun t =>
                hXcv.add_smul_sub_mem hz hx (Set.projIcc (0:ℝ) 1 zero_le_one t).2
              have hℓc : Continuous ℓ := by
                have := (continuous_subtype_val.comp (continuous_projIcc (a := (0:ℝ)) (b := 1) (h := zero_le_one)))
                exact continuous_const.add (this.smul continuous_const)
              have hℓeq : ∀ t ∈ Set.Icc (0:ℝ) 1, ℓ t = z + t • (x - z) := by
                intro t ht; simp [ℓ, Set.projIcc_of_mem _ ht]
              let G : Ξ → ℝ → ENNReal := fun ξ t => ‖stochGrad F (ℓ t) ξ‖ₑ
              have hGm : Measurable (Function.uncurry G) := by
                have h1 : Measurable (fun q : Ξ × ℝ => ((⟨ℓ q.2, hℓX q.2⟩ : X), q.1)) := by
                  refine Measurable.prodMk ?_ measurable_fst
                  exact (hℓc.measurable.comp measurable_snd).subtype_mk
                exact (hA1.measurable_grad.comp h1).enorm
              have hA : ∀ᵐ ξ ∂μ, ‖F x ξ - F z ξ‖ₑ ≤ ∫⁻ t in Set.Icc (0:ℝ) 1, G ξ t * ‖x - z‖ₑ := by
                filter_upwards [hA1.differentiable] with ξ hξ
                by_cases htop : ∫⁻ t in Set.Icc (0:ℝ) 1, G ξ t * ‖x - z‖ₑ = ⊤
                · rw [htop]; exact le_top
                let φ : ℝ → ℝ := fun t => F (z + t • (x - z)) ξ
                let φ' : ℝ → ℝ := fun t => inner ℝ (stochGrad F (ℓ t) ξ) (x - z)
                have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt φ (φ' t) t := by
                  intro t ht
                  rw [Set.uIcc_of_le zero_le_one] at ht
                  have hmem : z + t • (x - z) ∈ X := hXcv.add_smul_sub_mem hz hx ht
                  have hg : HasGradientAt (fun y => F y ξ) (stochGrad F (z + t • (x - z)) ξ)
                      (z + t • (x - z)) := (hξ _ hmem).hasGradientAt
                  have hline : HasDerivAt (fun s : ℝ => z + s • (x - z)) (x - z) t := by
                    simpa using ((hasDerivAt_id t).smul_const (x - z)).const_add z
                  have := (hasGradientAt_iff_hasFDerivAt.mp hg).comp_hasDerivAt t hline
                  have heq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
                      (stochGrad F (z + t • (x - z)) ξ)) (x - z) =
                      inner ℝ (stochGrad F (z + t • (x - z)) ξ) (x - z) := by simp
                  rw [heq] at this
                  simp only [φ', hℓeq t ht]
                  exact this
                have hφ'm : Measurable φ' := by
                  have h1 : Measurable (fun t : ℝ => ((⟨ℓ t, hℓX t⟩ : X), ξ)) :=
                    (hℓc.measurable.subtype_mk).prodMk measurable_const
                  exact (hA1.measurable_grad.comp h1).inner measurable_const
                have hb : ∀ t, ‖φ' t‖ₑ ≤ G ξ t * ‖x - z‖ₑ := by
                  intro t
                  simp only [φ', G, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
                  exact nnnorm_inner_le_nnnorm _ _
                have hφ'int : IntervalIntegrable φ' volume 0 1 := by
                  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
                  refine ⟨hφ'm.aestronglyMeasurable, ?_⟩
                  exact lt_of_le_of_lt (lintegral_mono fun t => hb t) (lt_top_iff_ne_top.2 htop)
                have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hφ'int
                have h0 : φ 0 = F z ξ := by simp [φ]
                have h1 : φ 1 = F x ξ := by simp [φ]
                rw [← h0, ← h1, ← hFTC, intervalIntegral.integral_of_le zero_le_one]
                calc _ ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1, ‖φ' t‖ₑ := enorm_integral_le_lintegral_enorm _
                  _ ≤ ∫⁻ t in Set.Icc (0:ℝ) 1, ‖φ' t‖ₑ := lintegral_mono_set Set.Ioc_subset_Icc_self
                  _ ≤ _ := lintegral_mono fun t => hb t
              calc ‖objective F μ x - objective F μ z‖ₑ = ‖∫ ξ, (F x ξ - F z ξ) ∂μ‖ₑ := by
                    unfold objective; rw [integral_sub (hA1.integrable x hx) (hA1.integrable z hz)]
                _ ≤ ∫⁻ ξ, ‖F x ξ - F z ξ‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
                _ ≤ ∫⁻ ξ, (∫⁻ t in Set.Icc (0:ℝ) 1, G ξ t * ‖x - z‖ₑ) ∂μ := lintegral_mono_ae hA
                _ = ∫⁻ t in Set.Icc (0:ℝ) 1, (∫⁻ ξ, G ξ t * ‖x - z‖ₑ ∂μ) :=
                    lintegral_lintegral_swap ((hGm.mul_const _).aemeasurable)
                _ ≤ ∫⁻ t in Set.Icc (0:ℝ) 1, ENNReal.ofReal ((1 + B) / 2) * ‖x - z‖ₑ := by
                    apply lintegral_mono; intro t
                    dsimp only
                    rw [lintegral_mul_const' _ _ enorm_ne_top]
                    gcongr
                    exact hC _ (hℓX t)
                _ = ENNReal.ofReal ((1 + B) / 2) * ‖x - z‖ₑ := by
                    simp [Real.volume_Icc]
            refine LipschitzOnWith.continuousOn (K := Real.toNNReal ((1 + B) / 2)) ?_
            intro x hx z hz
            rw [edist_eq_enorm_sub, edist_eq_enorm_sub]
            exact hLip x hx z hz
          set S := solutionSet F μ X with hS
          obtain ⟨x0, hx0, hmin⟩ := hXc.exists_isMinOn hXne hcont
          have hSX : S ⊆ X := fun x hx => hx.1
          have hx0S : x0 ∈ S := ⟨hx0, fun z hz => hmin hz⟩
          have hSne : S.Nonempty := ⟨x0, hx0S⟩
          have : Nonempty S := ⟨⟨x0, hx0S⟩⟩
          have hSclosed : IsClosed S := by
            have h := hcont.preimage_isClosed_of_isClosed hXc.isClosed (isClosed_Iic (a := objective F μ x0))
            convert h using 1
            ext x
            exact ⟨fun ⟨hx, h⟩ => ⟨hx, h x0 hx0⟩, fun ⟨hx, h⟩ => ⟨hx, fun z hz => le_trans h (hmin hz)⟩⟩
          have hbdd : ∀ y, BddBelow (Set.range fun xs : S => energyAt X (xs : EuclideanSpace ℝ (Fin d)) y) := by
            intro y
            exact ⟨0, by rintro _ ⟨xs, rfl⟩; exact (sq_nonneg _).trans (hEA y xs (hSX xs.2))⟩
          have hge : ∀ y, Metric.infDist (proj X y) S ^ 2 ≤ energy X S y := by
            intro y
            apply le_ciInf
            intro xs
            refine le_trans ?_ (hEA y xs (hSX xs.2))
            rw [← dist_eq_norm]
            exact pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem xs.2) 2
          refine ⟨fun y => ⟨(sq_nonneg _).trans (hge y), ?_⟩, ?_⟩
          · constructor
            · intro h0
              have h2 : Metric.infDist (proj X y) S = 0 := by
                have := hge y
                rw [h0] at this
                exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))
              rw [← hSclosed.closure_eq, Metric.mem_closure_iff_infDist_zero hSne]
              exact h2
            · intro hp
              apply le_antisymm
              · exact (ciInf_le (hbdd y) ⟨_, hp⟩).trans (le_of_eq (hEA0 y))
              · exact (sq_nonneg _).trans (hge y)
          · intro ys hys
            have hs : Tendsto (fun n => Real.sqrt (energy X S (ys n))) atTop (𝓝 0) := by
              have := (Real.continuous_sqrt.tendsto 0).comp hys
              rw [Real.sqrt_zero] at this
              exact this
            apply squeeze_zero (fun n => Metric.infDist_nonneg) _ hs
            intro n
            exact (le_abs_self _).trans (Real.abs_le_sqrt (hge _))
