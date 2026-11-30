-- Prove2me | solution 1 for ResidualsDRO.Wass.Supplement.lemma_24
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:14:55.78112+00:00
-- url     : https://prove2.me/submissions/b7deb9a0-cf0b-4466-a297-bb6a422a6348

import Mathlib
import Definitions.hex_da.hex_e4.Def_ResidualsDRO_Wass_Supplement_Infinity

open MeasureTheory Filter
open scoped ENNReal Topology

open ResidualsDRO
open ResidualsDRO.Wass
open ResidualsDRO.Wass.Supplement

/-- Full source conclusion, at a fixed covariate satisfying the almost-everywhere hypotheses; sample sizes start at one. -/
theorem solution
    {dx dy dz : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model dx dy dz Ω) (P : Measure Ω) (x : E dx)
    (p a c₁ c₂ : ℝ) (κ : ℕ → ℝ → ℝ) (α : ℕ → ℝ)
    (h : WAssumptions M P x p a c₁ c₂ κ α)
    (Q : ℕ → Ω → Measure (E dy))
    (hQ : ∀ n, 1 ≤ n → ∀ ω, Q n ω ∈ WassersteinDRO.Duality.ambiguitySet
      (radii κ p a c₁ c₂ dy α n) p M.D.𝒴 (PER M x n ω)) :
    (∀ n, 1 ≤ n → ENNReal.ofReal (1 - α n) ≤ P {ω |
      WassersteinDRO.Duality.wassersteinDistance p (law M x) (Q n ω) ≤
        ENNReal.ofReal (2 * radii κ p a c₁ c₂ dy α n)}) ∧
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      WassersteinDRO.Duality.wassersteinDistance p (law M x) (Q n ω) ≤
        ENNReal.ofReal (2 * radii κ p a c₁ c₂ dy α n)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n =>
      WassersteinDRO.Duality.wassersteinDistance p (law M x) (Q n ω)) atTop (𝓝 0)) := by
        obtain ⟨hS, hIID, hC, hA2, hA6, hWR⟩ := h
        obtain ⟨_, hPprob, _, _, _, _, _, _, _, hconv, hproj, _, _, _, _, _, hae, _⟩ := hS
        obtain ⟨hdy, hp, _, ⟨hpa, _⟩, hc1, hc2, hconc⟩ := hC
        obtain ⟨hα, hsum, hζ⟩ := hA6
        have hp0 : 0 < p := by linarith
        have hp1 : 0 < 1 / p := by positivity
        have TRI : ∀ (A B C : Measure (EuclideanSpace ℝ (Fin dy))), IsFiniteMeasure B →
            WassersteinDRO.Duality.wassersteinDistance p A C ≤
              WassersteinDRO.Duality.wassersteinDistance p A B + WassersteinDRO.Duality.wassersteinDistance p B C := by
          intro A B C hB
          have hp0 : 0 < p := by linarith
          have hp1 : 0 < 1 / p := by positivity
          have key : ∀ (π1 π2 : Measure (EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy))),
              (π1.map Prod.fst = A ∧ π1.map Prod.snd = B) → (π2.map Prod.fst = B ∧ π2.map Prod.snd = C) →
              WassersteinDRO.Duality.wassersteinDistance p A C ≤
                (∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π1) ^ (1 / p) +
                (∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π2) ^ (1 / p) := by
            intro π1 π2 h1 h2
            have hf1 : IsFiniteMeasure π1 := ⟨by
              have : (π1.map Prod.snd) Set.univ = B Set.univ := by rw [h1.2]
              rw [Measure.map_apply measurable_snd MeasurableSet.univ] at this
              rw [Set.preimage_univ] at this; rw [this]; exact measure_lt_top B _⟩
            have hf2 : IsFiniteMeasure π2 := ⟨by
              have : (π2.map Prod.fst) Set.univ = B Set.univ := by rw [h2.1]
              rw [Measure.map_apply measurable_fst MeasurableSet.univ] at this
              rw [Set.preimage_univ] at this; rw [this]; exact measure_lt_top B _⟩
            set σ := π1.map Prod.swap with hσdef
            have hσfst : σ.fst = B := by
              rw [Measure.fst, hσdef, Measure.map_map measurable_fst measurable_swap]
              exact h1.2
            have hπ2fst : π2.fst = B := h2.1
            have hσ : B.compProd σ.condKernel = σ := by
              rw [← hσfst]; exact Measure.disintegrate σ σ.condKernel
            have hπ2 : B.compProd π2.condKernel = π2 := by
              rw [← hπ2fst]; exact Measure.disintegrate π2 π2.condKernel
            set Γ := B.compProd (σ.condKernel.prod π2.condKernel) with hΓdef
            have m1 : Measurable (fun t : EuclideanSpace ℝ (Fin dy) × (EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy)) => (t.1, t.2.1)) := by fun_prop
            have m2 : Measurable (fun t : EuclideanSpace ℝ (Fin dy) × (EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy)) => (t.1, t.2.2)) := by fun_prop
            have m3 : Measurable (fun t : EuclideanSpace ℝ (Fin dy) × (EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy)) => (t.2.1, t.2.2)) := by fun_prop
            have hΓ1 : Γ.map (fun t => (t.1, t.2.1)) = σ := by
              ext s hs
              rw [Measure.map_apply m1 hs, hΓdef, Measure.compProd_apply (m1 hs)]
              conv_rhs => rw [← hσ]
              rw [Measure.compProd_apply hs]
              congr 1; funext b
              rw [ProbabilityTheory.Kernel.prod_apply]
              have : Prod.mk b ⁻¹' ((fun t : EuclideanSpace ℝ (Fin dy) × (EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy)) => (t.1, t.2.1)) ⁻¹' s) = (Prod.mk b ⁻¹' s) ×ˢ Set.univ := by
                ext y; simp
              rw [this, Measure.prod_prod, measure_univ, mul_one]
            have hΓ2 : Γ.map (fun t => (t.1, t.2.2)) = π2 := by
              ext s hs
              rw [Measure.map_apply m2 hs, hΓdef, Measure.compProd_apply (m2 hs)]
              conv_rhs => rw [← hπ2]
              rw [Measure.compProd_apply hs]
              congr 1; funext b
              rw [ProbabilityTheory.Kernel.prod_apply]
              have : Prod.mk b ⁻¹' ((fun t : EuclideanSpace ℝ (Fin dy) × (EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy)) => (t.1, t.2.2)) ⁻¹' s) = Set.univ ×ˢ (Prod.mk b ⁻¹' s) := by
                ext y; simp
              rw [this, Measure.prod_prod, measure_univ, one_mul]
            set γ := Γ.map (fun t => (t.2.1, t.2.2)) with hγdef
            have hγ1 : γ.map Prod.fst = A := by
              rw [hγdef, Measure.map_map measurable_fst m3]
              have : (Prod.fst ∘ fun t : EuclideanSpace ℝ (Fin dy) × (EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy)) => (t.2.1, t.2.2)) = Prod.snd ∘ (fun t => (t.1, t.2.1)) := rfl
              rw [this, ← Measure.map_map measurable_snd m1, hΓ1, hσdef, Measure.map_map measurable_snd measurable_swap]
              exact h1.1
            have hγ2 : γ.map Prod.snd = C := by
              rw [hγdef, Measure.map_map measurable_snd m3]
              have : (Prod.snd ∘ fun t : EuclideanSpace ℝ (Fin dy) × (EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy)) => (t.2.1, t.2.2)) = Prod.snd ∘ (fun t => (t.1, t.2.2)) := rfl
              rw [this, ← Measure.map_map measurable_snd m2, hΓ2]
              exact h2.2
            have hW : WassersteinDRO.Duality.wassersteinDistance p A C ≤
                (∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂γ) ^ (1 / p) := by
              unfold WassersteinDRO.Duality.wassersteinDistance
              exact ENNReal.rpow_le_rpow (iInf₂_le γ ⟨hγ1, hγ2⟩) hp1.le
            refine hW.trans ?_
            have hmeasc : Measurable (fun x : EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy) => ENNReal.ofReal (‖x.1 - x.2‖ ^ p)) := by fun_prop
            rw [hγdef, lintegral_map hmeasc m3]
            set F : EuclideanSpace ℝ (Fin dy) × (EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy)) → ℝ≥0∞ := fun t => ENNReal.ofReal ‖t.2.1 - t.1‖ with hF
            set G : EuclideanSpace ℝ (Fin dy) × (EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy)) → ℝ≥0∞ := fun t => ENNReal.ofReal ‖t.1 - t.2.2‖ with hG
            have hFm : AEMeasurable F Γ := by rw [hF]; fun_prop
            have hGm : AEMeasurable G Γ := by rw [hG]; fun_prop
            have hmono : (∫⁻ t, ENNReal.ofReal (‖t.2.1 - t.2.2‖ ^ p) ∂Γ) ≤ ∫⁻ t, (F + G) t ^ p ∂Γ := by
              apply lintegral_mono; intro t
              simp only [Pi.add_apply, hF, hG]
              rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
              apply ENNReal.rpow_le_rpow _ hp0.le
              apply ENNReal.ofReal_le_ofReal
              calc ‖t.2.1 - t.2.2‖ = ‖(t.2.1 - t.1) + (t.1 - t.2.2)‖ := by congr 1; abel
                _ ≤ _ := norm_add_le _ _
            have hFi : ∫⁻ t, F t ^ p ∂Γ = ∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π1 := by
              have hm' : Measurable (fun y : EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy) => ENNReal.ofReal (‖y.2 - y.1‖ ^ p)) := by fun_prop
              have : ∫⁻ t, F t ^ p ∂Γ = ∫⁻ t, (fun y : EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy) => ENNReal.ofReal (‖y.2 - y.1‖ ^ p)) ((fun t => (t.1, t.2.1)) t) ∂Γ := by
                congr 1; funext t; simp only [hF]; rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
              rw [this, ← lintegral_map hm' m1, hΓ1, hσdef, lintegral_map hm' measurable_swap]
              rfl
            have hGi : ∫⁻ t, G t ^ p ∂Γ = ∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π2 := by
              have : ∫⁻ t, G t ^ p ∂Γ = ∫⁻ t, (fun y : EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy) => ENNReal.ofReal (‖y.1 - y.2‖ ^ p)) ((fun t => (t.1, t.2.2)) t) ∂Γ := by
                congr 1; funext t; simp only [hG]; rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
              rw [this, ← lintegral_map hmeasc m2, hΓ2]
            calc (∫⁻ t, ENNReal.ofReal (‖t.2.1 - t.2.2‖ ^ p) ∂Γ) ^ (1 / p)
                ≤ (∫⁻ t, (F + G) t ^ p ∂Γ) ^ (1 / p) := ENNReal.rpow_le_rpow hmono hp1.le
              _ ≤ (∫⁻ t, F t ^ p ∂Γ) ^ (1 / p) + (∫⁻ t, G t ^ p ∂Γ) ^ (1 / p) :=
                  ENNReal.lintegral_Lp_add_le hFm hGm hp
              _ = _ := by rw [hFi, hGi]
          have e1 : ∀ (X Y : Measure (EuclideanSpace ℝ (Fin dy))), WassersteinDRO.Duality.wassersteinDistance p X Y =
              ⨅ (π : Measure (EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy))) (_ : π.map Prod.fst = X ∧ π.map Prod.snd = Y),
                (∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π) ^ (1 / p) := by
            intro X Y
            unfold WassersteinDRO.Duality.wassersteinDistance
            have h : ∀ (f : Measure (EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy)) → ℝ≥0∞), (⨅ i, f i) ^ (1 / p) = ⨅ i, f i ^ (1 / p) :=
              fun f => (ENNReal.orderIsoRpow (1 / p) hp1).map_iInf f
            have h' : ∀ (q : Prop) (f : q → ℝ≥0∞), (⨅ i, f i) ^ (1 / p) = ⨅ i, f i ^ (1 / p) :=
              fun q f => (ENNReal.orderIsoRpow (1 / p) hp1).map_iInf f
            rw [h]; congr 1; funext π; rw [h']
          rw [e1 A B, e1 B C, ENNReal.iInf_add]; refine le_iInf fun π1 => ?_
          rw [ENNReal.iInf_add]; refine le_iInf fun h1 => ?_
          rw [ENNReal.add_iInf]; refine le_iInf fun π2 => ?_
          rw [ENNReal.add_iInf]; exact le_iInf fun h2 => key π1 π2 h1 h2

        have SYM : ∀ (X Y : Measure (EuclideanSpace ℝ (Fin dy))),
            WassersteinDRO.Duality.wassersteinDistance p X Y ≤ WassersteinDRO.Duality.wassersteinDistance p Y X := by
          intro X Y
          unfold WassersteinDRO.Duality.wassersteinDistance
          apply ENNReal.rpow_le_rpow _ hp1.le
          refine le_iInf fun π => le_iInf fun hπ => ?_
          have a1 : (π.map Prod.swap).map Prod.fst = X := by
            rw [Measure.map_map measurable_fst measurable_swap]; exact hπ.2
          have a2 : (π.map Prod.swap).map Prod.snd = Y := by
            rw [Measure.map_map measurable_snd measurable_swap]; exact hπ.1
          refine (iInf₂_le (π.map Prod.swap) ⟨a1, a2⟩).trans (le_of_eq ?_)
          rw [lintegral_map (by fun_prop) measurable_swap]
          congr 1; funext x; simp only [Prod.fst_swap, Prod.snd_swap]; rw [norm_sub_rev]
        have DIAG : ∀ (n : ℕ), 1 ≤ n → ∀ (y w : Fin n → EuclideanSpace ℝ (Fin dy)),
            WassersteinDRO.Duality.wassersteinDistance p (WassersteinDRO.Duality.empiricalDistribution y)
              (WassersteinDRO.Duality.empiricalDistribution w) ≤
              ENNReal.ofReal (((n : ℝ)⁻¹ * ∑ i, ‖y i - w i‖ ^ p) ^ (1 / p)) := by
          intro n hn y w
          unfold WassersteinDRO.Duality.wassersteinDistance WassersteinDRO.Duality.empiricalDistribution
          set π : Measure (EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dy)) :=
            (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (y i, w i) with hπ
          have c1 : π.map Prod.fst = (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (y i) := by
            ext s hs
            rw [Measure.map_apply measurable_fst hs, hπ]
            simp [Measure.coe_finsetSum, Finset.sum_apply, Measure.dirac_apply' _ hs,
              Measure.dirac_apply' _ (measurable_fst hs)]
            rfl
          have c2 : π.map Prod.snd = (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (w i) := by
            ext s hs
            rw [Measure.map_apply measurable_snd hs, hπ]
            simp [Measure.coe_finsetSum, Finset.sum_apply, Measure.dirac_apply' _ hs,
              Measure.dirac_apply' _ (measurable_snd hs)]
            rfl
          refine (ENNReal.rpow_le_rpow (iInf₂_le π ⟨c1, c2⟩) hp1.le).trans (le_of_eq ?_)
          rw [hπ, lintegral_smul_measure, lintegral_finsetSum_measure]
          simp only [lintegral_dirac]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          rw [smul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn',
            ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1.le]
        have K2 : ∀ (Wf : Ω → ℝ≥0∞) (n : ℕ), 1 ≤ n → ∀ α' : ℝ, 0 < α' → α' < 1 →
            (∀ κ : ℝ, 0 < κ → P {ω | ENNReal.ofReal κ ≤ Wf ω} ≤ ENNReal.ofReal (if κ ≤ 1 then c₁ * Real.exp (-c₂ * n * κ ^ max ((dy : ℝ) / p) 2)
              else c₁ * Real.exp (-c₂ * n * κ ^ (a / p)))) →
            P {ω | ENNReal.ofReal (ResidualsDRO.Wass.kappa2 c₁ c₂ a p dy n α') < Wf ω} ≤ ENNReal.ofReal (α' / 2) := by
          intro Wf n hn α' hα0 hα1 hL
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          have hp0 : 0 < p := by linarith
          have hdy' : (0 : ℝ) < dy := by exact_mod_cast hdy
          set L := Real.log (2 * c₁ * α'⁻¹) with hLdef
          have hx0 : 0 < 2 * c₁ * α'⁻¹ := by positivity
          -- generic exp bound
          have hexp : ∀ κ : ℝ, 0 < κ → (if κ ≤ 1 then c₁ * Real.exp (-c₂ * n * κ ^ max ((dy : ℝ) / p) 2)
              else c₁ * Real.exp (-c₂ * n * κ ^ (a / p))) ≤ c₁ := by
            intro κ hκ
            split_ifs
            · have : -c₂ * n * κ ^ max ((dy : ℝ) / p) 2 ≤ 0 := by
                have := mul_nonneg (mul_nonneg hc2.le hn'.le) (Real.rpow_nonneg hκ.le (max ((dy : ℝ) / p) 2)); linarith
              nlinarith [Real.exp_le_one_iff.mpr this]
            · have : -c₂ * n * κ ^ (a / p) ≤ 0 := by
                have := mul_nonneg (mul_nonneg hc2.le hn'.le) (Real.rpow_nonneg hκ.le (a / p)); linarith
              nlinarith [Real.exp_le_one_iff.mpr this]
          have hval : c₁ * Real.exp (-L) = α' / 2 := by
            rw [hLdef, Real.exp_neg, Real.exp_log hx0]; field_simp
          rcases le_or_gt L 0 with hL0 | hL0
          · -- c₁ ≤ α'/2
            have hc : c₁ ≤ α' / 2 := by
              have : 2 * c₁ * α'⁻¹ ≤ 1 := (Real.log_nonpos_iff hx0.le).mp hL0
              have : 2 * c₁ * α'⁻¹ * α' ≤ α' := by nlinarith
              rw [mul_assoc, inv_mul_cancel₀ hα0.ne', mul_one] at this; linarith
            have hk2 : 0 ≤ ResidualsDRO.Wass.kappa2 c₁ c₂ a p dy n α' := by
              unfold ResidualsDRO.Wass.kappa2
              have hb : L / c₂ ≤ n := (div_nonpos_of_nonpos_of_nonneg hL0 hc2.le).trans hn'.le
              rw [← hLdef, if_pos hb]
              have hb0 : L / (c₂ * n) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hL0 (by positivity)
              rw [Real.rpow_def_of_nonpos hb0]
              split_ifs
              · positivity
              · positivity
              · apply mul_nonneg (Real.exp_pos _).le
                apply Real.cos_nonneg_of_mem_Icc
                have h1 : 0 < min (p / (dy : ℝ)) (1 / 2) := lt_min (by positivity) (by norm_num)
                have h2 : min (p / (dy : ℝ)) (1 / 2) ≤ 1 / 2 := min_le_right _ _
                constructor <;> nlinarith [Real.pi_pos]
            have hsub : {ω | ENNReal.ofReal (ResidualsDRO.Wass.kappa2 c₁ c₂ a p dy n α') < Wf ω} ⊆
                ⋃ m : ℕ, {ω | ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ Wf ω} := by
              intro ω hω
              simp only [Set.mem_setOf_eq] at hω
              have h0 : 0 < Wf ω := lt_of_le_of_lt (zero_le) hω
              rcases ENNReal.exists_inv_nat_lt h0.ne' with ⟨m, hm⟩
              refine Set.mem_iUnion.mpr ⟨m, ?_⟩
              simp only [Set.mem_setOf_eq]
              refine le_trans ?_ hm.le
              rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
                ENNReal.ofReal_natCast, ENNReal.ofReal_one]
              exact ENNReal.inv_le_inv.mpr le_self_add
            refine (measure_mono hsub).trans ?_
            have hmono : Monotone (fun m : ℕ => {ω | ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ Wf ω}) := by
              intro i j hij ω hω
              simp only [Set.mem_setOf_eq] at hω ⊢
              refine le_trans (ENNReal.ofReal_le_ofReal ?_) hω
              apply one_div_le_one_div_of_le (by positivity)
              have : (i : ℝ) ≤ j := by exact_mod_cast hij
              linarith
            rw [hmono.measure_iUnion]
            refine iSup_le fun m => (hL _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
            exact (hexp _ (by positivity)).trans hc
          · have hb0 : 0 < L / (c₂ * n) := by positivity
            have hsub : {ω | ENNReal.ofReal (ResidualsDRO.Wass.kappa2 c₁ c₂ a p dy n α') < Wf ω} ⊆
                {ω | ENNReal.ofReal (ResidualsDRO.Wass.kappa2 c₁ c₂ a p dy n α') ≤ Wf ω} :=
              fun ω hω => by simp only [Set.mem_setOf_eq] at hω ⊢; exact hω.le
            refine (measure_mono hsub).trans ?_
            have hcL : -c₂ * n * (L / (c₂ * n)) = -L := by field_simp
            unfold ResidualsDRO.Wass.kappa2
            rw [← hLdef]
            split_ifs with hb
            · have hb1 : L / (c₂ * n) ≤ 1 := by
                rw [div_le_one (by positivity)]; rw [div_le_iff₀ hc2] at hb; linarith
              have he0 : 0 < min (p / (dy : ℝ)) (1 / 2) := lt_min (by positivity) (by norm_num)
              have hk0 : 0 < (L / (c₂ * n)) ^ min (p / (dy : ℝ)) (1 / 2) := Real.rpow_pos_of_pos hb0 _
              refine (hL _ hk0).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
              rw [if_pos (Real.rpow_le_one hb0.le hb1 he0.le), ← Real.rpow_mul hb0.le]
              have hem : min (p / (dy : ℝ)) (1 / 2) * max ((dy : ℝ) / p) 2 = 1 := by
                rcases le_total ((dy : ℝ) / p) 2 with h | h
                · rw [max_eq_right h, min_eq_right]; · norm_num
                  rw [div_le_iff₀ hp0] at h
                  rw [le_div_iff₀ hdy']; linarith
                · rw [max_eq_left h, min_eq_left]; · field_simp
                  rw [le_div_iff₀ hp0] at h
                  rw [div_le_iff₀ hdy']; linarith
              rw [hem, Real.rpow_one, hcL, hval]
            · have hb1 : 1 < L / (c₂ * n) := by
                rw [one_lt_div (by positivity)]; rw [not_le, lt_div_iff₀ hc2] at hb; linarith
              have hpa0 : 0 < p / a := by apply div_pos hp0; linarith
              have hk1 : 1 < (L / (c₂ * n)) ^ (p / a) := Real.one_lt_rpow hb1 hpa0
              refine (hL _ (by linarith)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
              rw [if_neg (not_le.mpr hk1), ← Real.rpow_mul hb0.le]
              have ha0 : 0 < a := by linarith
              have hem : p / a * (a / p) = 1 := by
                rw [div_mul_div_comm, mul_comm p a, div_self (by positivity)]
              rw [hem, Real.rpow_one, hcL, hval]
        have NE : ∀ v : EuclideanSpace ℝ (Fin dy), ∀ y ∈ M.D.𝒴, ‖y - M.D.proj v‖ ≤ ‖y - v‖ := by
          intro v y hy
          obtain ⟨hu, hmin⟩ := hproj v
          have hbdd : BddBelow (Set.range fun w : M.D.𝒴 => ‖v - (w : EuclideanSpace ℝ (Fin dy))‖) :=
            ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
          have heq : ‖v - M.D.proj v‖ = ⨅ w : M.D.𝒴, ‖v - (w : EuclideanSpace ℝ (Fin dy))‖ := by
            haveI : Nonempty M.D.𝒴 := ⟨⟨_, hu⟩⟩
            apply le_antisymm
            · exact le_ciInf fun w => hmin w w.2
            · exact ciInf_le hbdd ⟨_, hu⟩
          have hin := (norm_eq_iInf_iff_real_inner_le_zero hconv hu).mp heq y hy
          have h1 : ‖y - v‖ ^ 2 = ‖y - M.D.proj v‖ ^ 2 - 2 * inner ℝ (y - M.D.proj v) (v - M.D.proj v) +
              ‖v - M.D.proj v‖ ^ 2 := by
            rw [show y - v = (y - M.D.proj v) - (v - M.D.proj v) by abel, norm_sub_sq_real]
          have h2 : inner ℝ (y - M.D.proj v) (v - M.D.proj v) ≤ 0 := by rw [real_inner_comm]; exact hin
          have h3 : ‖y - M.D.proj v‖ ^ 2 ≤ ‖y - v‖ ^ 2 := by nlinarith [sq_nonneg ‖v - M.D.proj v‖]
          exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h3
        have K2nn : ∀ n : ℕ, 1 ≤ n → ∀ α' : ℝ, 0 < α' → 0 ≤ ResidualsDRO.Wass.kappa2 c₁ c₂ a p dy n α' := by
          intro n hn α' hα0
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          have hdy' : (0 : ℝ) < dy := by exact_mod_cast hdy
          unfold ResidualsDRO.Wass.kappa2
          split_ifs with hb
          · rcases le_or_gt 0 (Real.log (2 * c₁ * α'⁻¹) / (c₂ * n)) with h0 | h0
            · exact Real.rpow_nonneg h0 _
            · rw [Real.rpow_def_of_neg h0]
              apply mul_nonneg (Real.exp_pos _).le
              apply Real.cos_nonneg_of_mem_Icc
              have h1 : 0 < min (p / (dy : ℝ)) (1 / 2) := lt_min (by positivity) (by norm_num)
              have h2 : min (p / (dy : ℝ)) (1 / 2) ≤ 1 / 2 := min_le_right _ _
              constructor <;> nlinarith [Real.pi_pos]
          · have : 0 < Real.log (2 * c₁ * α'⁻¹) / c₂ := by push_neg at hb; linarith
            have : 0 < Real.log (2 * c₁ * α'⁻¹) := by
              by_contra hc; push_neg at hc; have := div_nonpos_of_nonpos_of_nonneg hc hc2.le; linarith
            exact Real.rpow_nonneg (by positivity) _
        have hS0 : P {ω | ¬ ∀ i : ℕ, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴} = 0 := by
          have : ∀ᵐ ω ∂P, ∀ i : ℕ, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴 :=
            ae_all_iff.mpr fun i => (hae i).mono fun ω hω => hω.2
          exact this
        -- the bad event
        set bad : ℕ → Set Ω := fun n =>
          {ω | ¬ ∀ i : ℕ, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴} ∪
          {ω | κ n (α n / 4) ^ p < ‖M.D.fstar x - M.D.fhat n ω x‖ ^ p} ∪
          {ω | κ n (α n / 4) ^ p < (n : ℝ)⁻¹ * ∑ i : Fin n,
              ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ p} ∪
          {ω | ENNReal.ofReal (ResidualsDRO.Wass.kappa2 c₁ c₂ a p dy n (α n)) <
              WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x)} with hbad
        have Pbad : ∀ n, 1 ≤ n → P (bad n) ≤ ENNReal.ofReal (α n) := by
          intro n hn
          obtain ⟨hα0, hα1⟩ := hα n hn
          obtain ⟨_, hb1, hb2⟩ := hA2 n hn (α n / 4) (by positivity) (by linarith)
          have hb3 := K2 (fun ω => WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x))
            n hn (α n) hα0 hα1 (fun κ' hκ' => hconc n hn κ' hκ')
          refine ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)).trans ?_
          rw [hS0]
          calc 0 + P {ω | κ n (α n / 4) ^ p < ‖M.D.fstar x - M.D.fhat n ω x‖ ^ p} + _ + _
              ≤ 0 + ENNReal.ofReal (α n / 4) + ENNReal.ofReal (α n / 4) + ENNReal.ofReal (α n / 2) := by
                gcongr <;> first | exact hb1 | exact hb2 | exact hb3
            _ = ENNReal.ofReal (α n) := by
                rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
        have Good : ∀ n, 1 ≤ n → ∀ ω, ω ∉ bad n →
            WassersteinDRO.Duality.wassersteinDistance p (law M x) (Q n ω) ≤
              ENNReal.ofReal (2 * radii κ p a c₁ c₂ dy α n) := by
          intro n hn ω hω
          simp only [hbad, Set.mem_union, Set.mem_setOf_eq, not_or, not_lt, not_not] at hω
          obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hω
          obtain ⟨hα0, hα1⟩ := hα n hn
          obtain ⟨hκpos, _, _⟩ := hA2 n hn (α n / 4) (by positivity) (by linarith)
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          have hPstar : IsFiniteMeasure (Pstar M x n ω) := by
            unfold Pstar ResidualsDRO.Wass.trueEmpirical WassersteinDRO.Duality.empiricalDistribution
            constructor
            rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
            simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one, smul_eq_mul]
            exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by exact_mod_cast (by omega : 0 < n)))
              (ENNReal.natCast_lt_top n)
          have hPER : IsFiniteMeasure (PER M x n ω) := by
            unfold PER ResidualsDRO.Wass.erEmpirical WassersteinDRO.Duality.empiricalDistribution
            constructor
            rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
            simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one, smul_eq_mul]
            exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by exact_mod_cast (by omega : 0 < n)))
              (ENNReal.natCast_lt_top n)
          obtain ⟨_, _, hQW⟩ := hQ n hn ω
          set κn := κ n (α n / 4) with hκn
          set A := M.D.fstar x - M.D.fhat n ω x with hA
          set Bv : Fin n → EuclideanSpace ℝ (Fin dy) := fun i =>
            M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω) with hBv
          have hAle : ‖A‖ ≤ κn := (Real.rpow_le_rpow_iff (norm_nonneg _) hκpos.le hp0).mp h1
          have hmean0 : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Bv i‖ ^ p := by positivity
          have hBle : ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Bv i‖ ^ p) ^ (1 / p) ≤ κn := by
            calc ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Bv i‖ ^ p) ^ (1 / p) ≤ (κn ^ p) ^ (1 / p) :=
                  Real.rpow_le_rpow hmean0 h2 hp1.le
              _ = κn := by rw [← Real.rpow_mul hκpos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
          -- diagonal bound
          have hdiag := DIAG n hn (fun i => M.D.fstar x + M.D.eps i ω)
            (fun i => M.D.proj (M.D.fhat n ω x + ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω)
              (fun i => M.D.xs i ω) (fun i => M.D.eps i ω) i))
          have hpt : ∀ i : Fin n, ‖(M.D.fstar x + M.D.eps i ω) - M.D.proj (M.D.fhat n ω x +
              ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω) (fun i => M.D.xs i ω)
                (fun i => M.D.eps i ω) i)‖ ≤ ‖A‖ + ‖Bv i‖ := by
            intro i
            refine (NE _ _ (h0 i)).trans ?_
            have : (M.D.fstar x + M.D.eps i ω) - (M.D.fhat n ω x +
                ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω) (fun i => M.D.xs i ω)
                (fun i => M.D.eps i ω) i) = A - Bv i := by
              simp only [hA, hBv, ResidualsDRO.Wass.residual]; abel
            rw [this]; exact norm_sub_le _ _
          have hmink : ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖A‖ + ‖Bv i‖) ^ p) ^ (1 / p) ≤
              ‖A‖ + ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Bv i‖ ^ p) ^ (1 / p) := by
            have hm := Real.Lp_add_le Finset.univ (fun _ : Fin n => ‖A‖) (fun i => ‖Bv i‖) hp
            simp only [abs_of_nonneg (norm_nonneg _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul] at hm
            have habs : ∀ i, |‖A‖ + ‖Bv i‖| = ‖A‖ + ‖Bv i‖ := fun i => abs_of_nonneg (by positivity)
            simp only [habs] at hm
            have hc : ((n : ℝ) * ‖A‖ ^ p) ^ (1 / p) = (n : ℝ) ^ (1 / p) * ‖A‖ := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg _),
                mul_one_div_cancel hp0.ne', Real.rpow_one]
            rw [hc] at hm
            have hk : ((n : ℝ)⁻¹) ^ (1 / p) * (n : ℝ) ^ (1 / p) = 1 := by
              rw [Real.inv_rpow hn'.le, inv_mul_cancel₀ (by positivity)]
            have hpos : 0 ≤ ((n : ℝ)⁻¹) ^ (1 / p) := by positivity
            rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
            calc ((n : ℝ)⁻¹) ^ (1 / p) * (∑ i : Fin n, (‖A‖ + ‖Bv i‖) ^ p) ^ (1 / p)
                ≤ ((n : ℝ)⁻¹) ^ (1 / p) * ((n : ℝ) ^ (1 / p) * ‖A‖ + (∑ i : Fin n, ‖Bv i‖ ^ p) ^ (1 / p)) :=
                  mul_le_mul_of_nonneg_left hm hpos
              _ = (((n : ℝ)⁻¹) ^ (1 / p) * (n : ℝ) ^ (1 / p)) * ‖A‖ +
                  ((n : ℝ)⁻¹) ^ (1 / p) * (∑ i : Fin n, ‖Bv i‖ ^ p) ^ (1 / p) := by ring
              _ = _ := by rw [hk, one_mul]
          have hW2 : WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (PER M x n ω) ≤
              ENNReal.ofReal (ResidualsDRO.Wass.kappa1 (κ n) (α n)) := by
            refine hdiag.trans (ENNReal.ofReal_le_ofReal ?_)
            unfold ResidualsDRO.Wass.kappa1
            refine le_trans ?_ ((hmink.trans (add_le_add hAle hBle)).trans (le_of_eq (by ring)))
            apply Real.rpow_le_rpow (by positivity) _ hp1.le
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum; intro i _
            exact Real.rpow_le_rpow (norm_nonneg _) (hpt i) hp0.le
          have hk1 : 0 ≤ ResidualsDRO.Wass.kappa1 (κ n) (α n) := by
            unfold ResidualsDRO.Wass.kappa1; linarith
          have hk2 := K2nn n hn (α n) hα0
          have hrad : radii κ p a c₁ c₂ dy α n = ResidualsDRO.Wass.kappa1 (κ n) (α n) +
              ResidualsDRO.Wass.kappa2 c₁ c₂ a p dy n (α n) := rfl
          calc WassersteinDRO.Duality.wassersteinDistance p (law M x) (Q n ω)
              ≤ WassersteinDRO.Duality.wassersteinDistance p (law M x) (Pstar M x n ω) +
                (WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (PER M x n ω) +
                 WassersteinDRO.Duality.wassersteinDistance p (PER M x n ω) (Q n ω)) :=
                (TRI _ _ _ hPstar).trans (add_le_add le_rfl (TRI _ _ _ hPER))
            _ ≤ ENNReal.ofReal (ResidualsDRO.Wass.kappa2 c₁ c₂ a p dy n (α n)) +
                (ENNReal.ofReal (ResidualsDRO.Wass.kappa1 (κ n) (α n)) +
                 ENNReal.ofReal (radii κ p a c₁ c₂ dy α n)) := by
                gcongr
                · exact (SYM _ _).trans h3
                · exact (SYM _ _).trans hQW
            _ = ENNReal.ofReal (2 * radii κ p a c₁ c₂ dy α n) := by
                rw [← ENNReal.ofReal_add hk1 (by rw [hrad]; positivity),
                  ← ENNReal.ofReal_add hk2 (by rw [hrad]; positivity)]
                congr 1; rw [hrad]; ring
        set bad' : ℕ → Set Ω := fun n => if 1 ≤ n then bad n else ∅ with hbad'
        have Pbad' : ∀ n, P (bad' n) ≤ ENNReal.ofReal (α n) := by
          intro n
          by_cases hn : 1 ≤ n
          · simp only [hbad', if_pos hn]; exact Pbad n hn
          · simp only [hbad', if_neg hn, measure_empty]; exact zero_le
        have hfin : ∑' n, P (bad' n) ≠ ⊤ := by
          refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum Pbad')
          exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hsum.toNNReal
        have part2 : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
            WassersteinDRO.Duality.wassersteinDistance p (law M x) (Q n ω) ≤
              ENNReal.ofReal (2 * radii κ p a c₁ c₂ dy α n) := by
          filter_upwards [ae_eventually_notMem hfin] with ω hω
          filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
          apply Good n hn1 ω
          simpa only [hbad', if_pos hn1] using hn
        refine ⟨?_, part2, ?_⟩
        · intro n hn
          obtain ⟨hα0, _⟩ := hα n hn
          have hsub : (bad n)ᶜ ⊆ {ω | WassersteinDRO.Duality.wassersteinDistance p (law M x) (Q n ω) ≤
              ENNReal.ofReal (2 * radii κ p a c₁ c₂ dy α n)} := fun ω hω => Good n hn ω hω
          refine le_trans ?_ (measure_mono hsub)
          have h1 : (1 : ℝ≥0∞) ≤ P (bad n) + P (bad n)ᶜ := by
            rw [← measure_univ (μ := P)]
            exact (measure_mono (by rw [Set.union_compl_self])).trans (measure_union_le _ _)
          rw [ENNReal.ofReal_sub _ hα0.le, ENNReal.ofReal_one]
          calc 1 - ENNReal.ofReal (α n) ≤ 1 - P (bad n) := tsub_le_tsub_left (Pbad n hn) _
            _ ≤ P (bad n)ᶜ := tsub_le_iff_left.mpr h1
        · filter_upwards [part2] with ω hω
          have hlim : Tendsto (fun n => ENNReal.ofReal (2 * radii κ p a c₁ c₂ dy α n)) atTop (𝓝 0) := by
            have := ENNReal.tendsto_ofReal (hζ.const_mul 2)
            simpa using this
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
            (Eventually.of_forall fun _ => zero_le) hω
