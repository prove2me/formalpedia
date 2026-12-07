-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.a3_2_cumulant_continuous_in_time
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T11:01:24.45348+00:00
-- url     : https://prove2.me/submissions/4ba1fb56-5ae0-48c0-9816-fe38d0fcf8bd

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_f7.hex_ed.Thm_Kyprianou_Ch10_Draft_a3_0a_laplace_pos_le_one
import Theorems.hex_bb.hex_d0.Thm_Kyprianou_Ch10_Draft_a3_0d_hascumulant_extraction
import Theorems.hex_7e.hex_9b.Thm_Kyprianou_Ch10_Grey_branching_cumulant_start
import Theorems.hex_35.hex_d9.Thm_Kyprianou_Ch10_Grey_branching_cumulant_composition
import Theorems.hex_84.hex_76.Thm_Kyprianou_Ch10_Grey_actual_cumulant_concave
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- A3-2: the extracted cumulant is continuous in `t` on `Ici 0`.
Proved for a general `w` with `HasCumulant Y w` and `θ`-continuity `hθw`
(the specific cumulant is A3-0d; `hθw` is the A3-3 conclusion, a hypothesis).
At `t = 0`: the start donor. At `t₀ > 0` from the right: composition +
`hθw` + start donor. At `t₀ > 0` from the left: a concavity squeeze
(`actual_cumulant_concave` slope bounds + θ-monotonicity):
`|w s θ - w t₀ θ| ≤ w t₀ θ · |θ/φ - 1|` with `φ = w h θ → θ`, `s + h = t₀`. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hCd : HasCadlagPaths Y) (hC : ConservativePopulation Y)
    (hθ : ∀ t : Time, Continuous (fun θ : Time => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal))) :
    ∀ θ : Time, ContinuousOn (fun t : Time => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal)) (Set.Ici 0) := by
  have h0a := Draft.a3_0a_laplace_pos_le_one Y hB hM hCd hC
  have hu : HasCumulant Y (fun t θ => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal)) :=
    Draft.a3_0d_hascumulant_extraction Y hB hM hCd hC
  -- Laplace transform is antitone in `θ` (pointwise `expNegMass` bound).
  have hLmono : ∀ t : Time, Antitone (fun θ : Time => laplace Y 1 t θ) := by
    intro t θ₁ θ₂ h12
    unfold laplace
    apply lintegral_mono_ae
    apply ae_of_all
    intro ω
    have hpt : expNegMass θ₂ (Y.process t ω) ≤ expNegMass θ₁ (Y.process t ω) := by
      unfold expNegMass
      by_cases hm : Y.process t ω = ⊤
      · simp [hm]
      · rw [if_neg hm, if_neg hm]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have h12R : (θ₁ : ℝ) ≤ (θ₂ : ℝ) := by exact_mod_cast h12
        have hnn : 0 ≤ (Y.process t ω).toReal := ENNReal.toReal_nonneg
        have hmul := mul_le_mul_of_nonneg_right h12R hnn
        linarith
    exact hpt
  -- Generalised core: continuity in `t` for any cumulant `w` with `θ`-continuity.
  have gen : ∀ (w : Time → Time → Time), HasCumulant Y w →
      (∀ t : Time, Continuous (fun φ : Time => w t φ)) →
      ∀ θ : Time, ContinuousOn (fun t : Time => w t θ) (Set.Ici 0) := by
    intro w hw hθw θ
    have hstart := Grey.branching_cumulant_start Y hCd w hw
    have hcomp : ∀ s t θ : Time, w (s + t) θ = w s (w t θ) :=
      fun s t θ => Grey.branching_cumulant_composition Y hB hM w hw s t θ
    have hconc : ∀ t : Time, ConcaveOn ℝ (Ici (0 : ℝ)) (fun q : ℝ => (w t q.toNNReal : ℝ)) :=
      fun t => Grey.actual_cumulant_concave Y w hw t
    -- `w t 0 = 0`: `HasCumulant` at `x = 1, θ = 0` + A3-0a's `laplace · · 0 = 1`.
    have hw0 : ∀ t : Time, w t 0 = 0 := by
      intro t
      have h1 := hw 1 t 0
      rw [h0a.2 1 t] at h1
      simp only [expNegMass, ENNReal.coe_one, ENNReal.one_ne_top, if_false,
        ENNReal.toReal_one, mul_one] at h1
      -- h1 : (1 : Mass) = ENNReal.ofReal (Real.exp (-(w t 0 : ℝ)))
      have h2 : Real.exp (-(w t 0 : ℝ)) = 1 := by
        have h := congrArg ENNReal.toReal h1
        rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
        exact h.symm
      have h3 : -(w t 0 : ℝ) = 0 := by
        have hlog := congrArg Real.log h2
        rwa [Real.log_exp, Real.log_one] at hlog
      have h4 : (w t 0 : ℝ) = 0 := by linarith
      exact_mod_cast h4
    -- `w t ·` is monotone in `θ` (via `hLmono` + `expNegMass` at `x = 1`).
    have hmono : ∀ t : Time, Monotone (fun φ : Time => w t φ) := by
      intro t φ₁ φ₂ h12
      have hL := hLmono t h12
      dsimp only at hL
      rw [hw 1 t φ₂, hw 1 t φ₁] at hL
      simp only [expNegMass, ENNReal.coe_one, ENNReal.one_ne_top, if_false,
        ENNReal.toReal_one, mul_one] at hL
      have hR : Real.exp (-(w t φ₂ : ℝ)) ≤ Real.exp (-(w t φ₁ : ℝ)) := by
        have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hL
        rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _),
          ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
      have hle : -(w t φ₂ : ℝ) ≤ -(w t φ₁ : ℝ) := Real.exp_le_exp.mp hR
      have hle2 : (w t φ₁ : ℝ) ≤ (w t φ₂ : ℝ) := by linarith
      exact_mod_cast hle2
    by_cases hθ0' : θ = 0
    · subst hθ0'
      have heq : (fun t : Time => w t 0) = fun _ => (0 : Time) := funext fun t => hw0 t
      rw [heq]
      exact continuousOn_const
    · have hθpos : 0 < θ := lt_of_le_of_ne' (show (0 : Time) ≤ θ by positivity) hθ0'
      have hθR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθpos
      have hθne : (θ : ℝ) ≠ 0 := ne_of_gt hθR
      -- Real-valued continuity, then transfer back via `Real.toNNReal`.
      have hR : Continuous (fun t : Time => (w t θ : ℝ)) := by
        rw [continuous_iff_continuousAt]
        intro t₀
        by_cases ht0 : t₀ = 0
        · subst ht0
          show Tendsto (fun t : Time => (w t θ : ℝ)) (𝓝 0) (𝓝 ((w 0 θ : ℝ)))
          rw [hstart.1 θ]
          exact (NNReal.continuous_coe.tendsto θ).comp (hstart.2 θ hθpos)
        · have ht0pos : 0 < t₀ := lt_of_le_of_ne' (show (0 : Time) ≤ t₀ by positivity) ht0
          rw [Metric.continuousAt_iff]
          intro ε hε
          -- `δ₂` from `θ`-continuity of `w t₀ ·` at `θ` (real form).
          have hcontθ : Continuous (fun φ : Time => (w t₀ φ : ℝ)) :=
            NNReal.continuous_coe.comp (hθw t₀)
          obtain ⟨δ₂, hδ₂pos, hδ₂⟩ :=
            (Metric.eventually_nhds_iff.mp
              ((Metric.tendsto_nhds.mp (hcontθ.tendsto θ)) ε hε))
          -- `η`: smallness for `|w h θ - θ|`; `K` is the squeeze constant.
          set K : ℝ := 2 * (w t₀ θ : ℝ) / (θ : ℝ) with hKdef
          have hK : 0 ≤ K := by
            rw [hKdef]
            positivity
          set η : ℝ := min ((θ : ℝ) / 2) (min δ₂ (ε / (K + 1))) with hηdef
          have hηpos : 0 < η := by
            rw [hηdef]
            refine lt_min ?_ (lt_min hδ₂pos ?_)
            · linarith
            · apply div_pos hε
              linarith
          have hηθ : η ≤ (θ : ℝ) / 2 := by rw [hηdef]; exact min_le_left _ _
          have hηδ : η ≤ δ₂ := by
            rw [hηdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
          have hηε : η ≤ ε / (K + 1) := by
            rw [hηdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
          have hstartR : Tendsto (fun h : Time => (w h θ : ℝ)) (𝓝 0) (𝓝 ((θ : ℝ))) :=
            (NNReal.continuous_coe.tendsto θ).comp (hstart.2 θ hθpos)
          obtain ⟨δ₁, hδ₁pos, hδ₁⟩ :=
            (Metric.eventually_nhds_iff.mp
              ((Metric.tendsto_nhds.mp hstartR) η hηpos))
          refine ⟨δ₁, hδ₁pos, fun t ht => ?_⟩
          have htR : |(t : ℝ) - (t₀ : ℝ)| < δ₁ := by
            rwa [NNReal.dist_eq] at ht
          rcases le_total t₀ t with hle | hle
          · -- Right: `t = t₀ + h`, `w t θ = w t₀ (w h θ)`.
            have ht_eq : t = t₀ + (t - t₀) := (add_tsub_cancel_of_le hle).symm
            have hdisth : dist (t - t₀) 0 < δ₁ := by
              rw [NNReal.dist_eq, NNReal.coe_sub hle]
              simp only [NNReal.coe_zero, sub_zero]
              have hnn : (0:ℝ) ≤ (t:ℝ) - (t₀:ℝ) := by
                have hleR : (t₀:ℝ) ≤ (t:ℝ) := by exact_mod_cast hle
                linarith
              rw [abs_of_nonneg hnn]
              rwa [abs_of_nonneg hnn] at htR
            have hφ' : |(w (t - t₀) θ : ℝ) - (θ : ℝ)| < η := by
              have htmp := hδ₁ hdisth
              rwa [Real.dist_eq] at htmp
            have hφ2 : dist (w (t - t₀) θ) θ < δ₂ := by
              have hlt : |(w (t - t₀) θ : ℝ) - (θ : ℝ)| < δ₂ :=
                lt_of_lt_of_le hφ' hηδ
              rwa [← NNReal.dist_eq] at hlt
            have hclose := hδ₂ hφ2
            rw [ht_eq, hcomp t₀ (t - t₀) θ]
            exact hclose
          · -- Left: `t₀ = t + h`, squeeze via concavity.
            have ht0_eq : t₀ = t + (t₀ - t) := by
              have h1 := tsub_add_cancel_of_le hle
              rw [add_comm (t₀ - t) t] at h1
              exact h1.symm
            have hdisth : dist (t₀ - t) 0 < δ₁ := by
              rw [NNReal.dist_eq, NNReal.coe_sub hle]
              simp only [NNReal.coe_zero, sub_zero]
              have hnn : (0:ℝ) ≤ (t₀:ℝ) - (t:ℝ) := by
                have hleR : (t:ℝ) ≤ (t₀:ℝ) := by exact_mod_cast hle
                linarith
              rw [abs_of_nonneg hnn]
              rw [abs_sub_comm, abs_of_nonneg hnn] at htR
              exact htR
            set φ : Time := w (t₀ - t) θ with hφdef
            have hφ : |(φ : ℝ) - (θ : ℝ)| < η := by
              have htmp := hδ₁ hdisth
              rw [Real.dist_eq] at htmp
              rw [← hφdef] at htmp
              exact htmp
            have hφθ : |(φ : ℝ) - (θ : ℝ)| < (θ : ℝ) / 2 := lt_of_lt_of_le hφ hηθ
            have hφlo : (θ : ℝ) / 2 < (φ : ℝ) := by
              have h2 := neg_lt_of_abs_lt hφθ
              linarith
            have hφR : (0:ℝ) < (φ : ℝ) := by linarith
            have hφne : (φ : ℝ) ≠ 0 := ne_of_gt hφR
            have hφpos : 0 < φ := by exact_mod_cast hφR
            have hwt0 : (w t φ : ℝ) = (w t₀ θ : ℝ) := by
              rw [ht0_eq, hcomp t (t₀ - t) θ, ← hφdef]
            -- Concavity facts for `f q = (w t q.toNNReal : ℝ)`.
            have hf := hconc t
            have hfθ : (fun q : ℝ => (w t q.toNNReal : ℝ)) (θ : ℝ) = (w t θ : ℝ) := by
              simp only [Real.toNNReal_coe]
            have hfφ : (fun q : ℝ => (w t q.toNNReal : ℝ)) (φ : ℝ) = (w t φ : ℝ) := by
              simp only [Real.toNNReal_coe]
            have hf0 : (fun q : ℝ => (w t q.toNNReal : ℝ)) (0 : ℝ) = 0 := by
              simp only [Real.toNNReal_zero, hw0 t, NNReal.coe_zero]
            -- Tail: `K * |φ - θ| < ε`.
            have htail : K * |(φ : ℝ) - (θ : ℝ)| < ε := by
              have h1 : K * |(φ : ℝ) - (θ : ℝ)| ≤ K * η :=
                mul_le_mul_of_nonneg_left hφ.le hK
              have h2 : K * η ≤ K * (ε / (K + 1)) :=
                mul_le_mul_of_nonneg_left hηε hK
              have h3 : K * (ε / (K + 1)) < ε := by
                have hK1 : (0:ℝ) < K + 1 := by linarith
                rw [mul_div_assoc', div_lt_iff₀ hK1]
                nlinarith [hε, hK]
              exact lt_of_le_of_lt (le_trans h1 h2) h3
            have hsqueeze : |(w t θ : ℝ) - (w t₀ θ : ℝ)| < ε := by
              rcases le_total θ φ with hc | hc
              · -- `θ ≤ φ`: `(w t₀ θ)·θ/φ ≤ w t θ ≤ w t₀ θ`.
                have hmono1 : (w t θ : ℝ) ≤ (w t φ : ℝ) := by exact_mod_cast hmono t hc
                have hcc := hf.2 (show (φ : ℝ) ∈ Ici (0:ℝ) from mem_Ici.mpr (le_of_lt hφR))
                  (show (0:ℝ) ∈ Ici (0:ℝ) from mem_Ici.mpr le_rfl)
                  (show (0:ℝ) ≤ (θ : ℝ) / (φ : ℝ) from by positivity)
                  (show (0:ℝ) ≤ 1 - (θ : ℝ) / (φ : ℝ) from by
                    have hleR : (θ:ℝ) ≤ (φ:ℝ) := by exact_mod_cast hc
                    have hle1 : (θ:ℝ) / (φ:ℝ) ≤ 1 := (div_le_one hφR).mpr hleR
                    linarith)
                  (show (θ : ℝ) / (φ : ℝ) + (1 - (θ : ℝ) / (φ : ℝ)) = 1 from by ring)
                have harg : ((θ : ℝ) / (φ : ℝ)) • (φ : ℝ) + (1 - (θ : ℝ) / (φ : ℝ)) • (0 : ℝ)
                    = (θ : ℝ) := by
                  rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
                  exact div_mul_cancel₀ _ (ne_of_gt hφR)
                rw [harg, hfθ, hfφ, hf0] at hcc
                simp only [smul_eq_mul, mul_zero, add_zero] at hcc
                -- hcc : `(θ/φ) * (w t φ : ℝ) ≤ (w t θ : ℝ)`
                have hlo : (θ : ℝ) / (φ : ℝ) * (w t₀ θ : ℝ) ≤ (w t θ : ℝ) := by
                  rw [← hwt0]; exact hcc
                have hdiff : (w t₀ θ : ℝ) - (w t θ : ℝ) ≤ K * ((φ : ℝ) - (θ : ℝ)) := by
                  have hstep : (w t₀ θ : ℝ) - (w t θ : ℝ)
                      ≤ (w t₀ θ : ℝ) * (1 - (θ : ℝ) / (φ : ℝ)) := by
                    have h2 : (w t₀ θ : ℝ) * (1 - (θ : ℝ) / (φ : ℝ))
                        = (w t₀ θ : ℝ) - (θ : ℝ) / (φ : ℝ) * (w t₀ θ : ℝ) := by ring
                    linarith [hlo, h2]
                  have hstep2 : (w t₀ θ : ℝ) * (1 - (θ : ℝ) / (φ : ℝ))
                      ≤ K * ((φ : ℝ) - (θ : ℝ)) := by
                    have h1 : (w t₀ θ : ℝ) * (1 - (θ : ℝ) / (φ : ℝ))
                        = (w t₀ θ : ℝ) * ((φ : ℝ) - (θ : ℝ)) / (φ : ℝ) := by
                      rw [eq_div_iff hφne, mul_assoc]
                      have e : (1 - (θ : ℝ) / (φ : ℝ)) * (φ : ℝ) = (φ : ℝ) - (θ : ℝ) := by
                        rw [sub_mul, one_mul, div_mul_cancel₀ _ hφne]
                      rw [e]
                    rw [h1]
                    have h2 : (w t₀ θ : ℝ) * ((φ : ℝ) - (θ : ℝ)) / (φ : ℝ)
                        ≤ (w t₀ θ : ℝ) * ((φ : ℝ) - (θ : ℝ)) / ((θ : ℝ) / 2) := by
                      apply div_le_div_of_nonneg_left
                      · apply mul_nonneg (NNReal.coe_nonneg _)
                        have hleR : (θ:ℝ) ≤ (φ:ℝ) := by exact_mod_cast hc
                        linarith
                      · linarith
                      · exact le_of_lt hφlo
                    have h3 : (w t₀ θ : ℝ) * ((φ : ℝ) - (θ : ℝ)) / ((θ : ℝ) / 2)
                        = K * ((φ : ℝ) - (θ : ℝ)) := by
                      rw [hKdef, div_div_eq_mul_div]
                      ring
                    exact le_trans h2 h3.le
                  exact le_trans hstep hstep2
                have hge : (w t θ : ℝ) ≤ (w t₀ θ : ℝ) := by
                  rw [← hwt0]; exact hmono1
                have hKφ : K * ((φ : ℝ) - (θ : ℝ)) ≤ K * |(φ : ℝ) - (θ : ℝ)| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) hK
                have hsub : (0:ℝ) ≤ (w t₀ θ : ℝ) - (w t θ : ℝ) := by linarith [hge]
                rw [abs_sub_comm, abs_of_nonneg hsub]
                exact lt_of_le_of_lt (le_trans hdiff hKφ) htail
              · -- `φ ≤ θ`: `w t₀ θ ≤ w t θ ≤ (w t₀ θ)·θ/φ`.
                have hmono1 : (w t φ : ℝ) ≤ (w t θ : ℝ) := by exact_mod_cast hmono t hc
                have hcc := hf.2 (show (θ : ℝ) ∈ Ici (0:ℝ) from mem_Ici.mpr (le_of_lt hθR))
                  (show (0:ℝ) ∈ Ici (0:ℝ) from mem_Ici.mpr le_rfl)
                  (show (0:ℝ) ≤ (φ : ℝ) / (θ : ℝ) from by positivity)
                  (show (0:ℝ) ≤ 1 - (φ : ℝ) / (θ : ℝ) from by
                    have hleR : (φ:ℝ) ≤ (θ:ℝ) := by exact_mod_cast hc
                    have hle1 : (φ:ℝ) / (θ:ℝ) ≤ 1 := (div_le_one hθR).mpr hleR
                    linarith)
                  (show (φ : ℝ) / (θ : ℝ) + (1 - (φ : ℝ) / (θ : ℝ)) = 1 from by ring)
                have harg : ((φ : ℝ) / (θ : ℝ)) • (θ : ℝ) + (1 - (φ : ℝ) / (θ : ℝ)) • (0 : ℝ)
                    = (φ : ℝ) := by
                  rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
                  exact div_mul_cancel₀ _ (ne_of_gt hθR)
                rw [harg, hfθ, hfφ, hf0] at hcc
                simp only [smul_eq_mul, mul_zero, add_zero] at hcc
                -- hcc : `(φ/θ) * (w t θ : ℝ) ≤ (w t φ : ℝ)`
                have hhi : (w t θ : ℝ) ≤ (θ : ℝ) / (φ : ℝ) * (w t₀ θ : ℝ) := by
                  have h1 : (φ : ℝ) / (θ : ℝ) * (w t θ : ℝ) ≤ (w t₀ θ : ℝ) := by
                    rw [← hwt0]; exact hcc
                  have hpos : (0:ℝ) < (φ : ℝ) / (θ : ℝ) := by positivity
                  have h2 : (w t θ : ℝ) ≤ (w t₀ θ : ℝ) / ((φ : ℝ) / (θ : ℝ)) := by
                    rw [le_div_iff₀ hpos, mul_comm]
                    exact h1
                  have h3 : (w t₀ θ : ℝ) / ((φ : ℝ) / (θ : ℝ))
                      = (θ : ℝ) / (φ : ℝ) * (w t₀ θ : ℝ) := by
                    rw [div_div_eq_mul_div]
                    ring
                  rwa [h3] at h2
                have hdiff : (w t θ : ℝ) - (w t₀ θ : ℝ) ≤ K * ((θ : ℝ) - (φ : ℝ)) := by
                  have hstep : (w t θ : ℝ) - (w t₀ θ : ℝ)
                      ≤ (w t₀ θ : ℝ) * ((θ : ℝ) / (φ : ℝ) - 1) := by
                    have h2 : (w t₀ θ : ℝ) * ((θ : ℝ) / (φ : ℝ) - 1)
                        = (θ : ℝ) / (φ : ℝ) * (w t₀ θ : ℝ) - (w t₀ θ : ℝ) := by ring
                    linarith [hhi, h2]
                  have hstep2 : (w t₀ θ : ℝ) * ((θ : ℝ) / (φ : ℝ) - 1)
                      ≤ K * ((θ : ℝ) - (φ : ℝ)) := by
                    have h1 : (w t₀ θ : ℝ) * ((θ : ℝ) / (φ : ℝ) - 1)
                        = (w t₀ θ : ℝ) * ((θ : ℝ) - (φ : ℝ)) / (φ : ℝ) := by
                      rw [eq_div_iff hφne, mul_assoc]
                      have e : ((θ : ℝ) / (φ : ℝ) - 1) * (φ : ℝ) = (θ : ℝ) - (φ : ℝ) := by
                        rw [sub_mul, div_mul_cancel₀ _ hφne, one_mul]
                      rw [e]
                    rw [h1]
                    have h2 : (w t₀ θ : ℝ) * ((θ : ℝ) - (φ : ℝ)) / (φ : ℝ)
                        ≤ (w t₀ θ : ℝ) * ((θ : ℝ) - (φ : ℝ)) / ((θ : ℝ) / 2) := by
                      apply div_le_div_of_nonneg_left
                      · apply mul_nonneg (NNReal.coe_nonneg _)
                        have hleR : (φ:ℝ) ≤ (θ:ℝ) := by exact_mod_cast hc
                        linarith
                      · linarith
                      · exact le_of_lt hφlo
                    have h3 : (w t₀ θ : ℝ) * ((θ : ℝ) - (φ : ℝ)) / ((θ : ℝ) / 2)
                        = K * ((θ : ℝ) - (φ : ℝ)) := by
                      rw [hKdef, div_div_eq_mul_div]
                      ring
                    exact le_trans h2 h3.le
                  exact le_trans hstep hstep2
                have hge : (w t₀ θ : ℝ) ≤ (w t θ : ℝ) := by
                  rw [← hwt0]; exact hmono1
                have hφθle : (φ : ℝ) - (θ : ℝ) ≤ 0 := by
                  have hleR : (φ:ℝ) ≤ (θ:ℝ) := by exact_mod_cast hc
                  linarith
                have hKφ : K * ((θ : ℝ) - (φ : ℝ)) ≤ K * |(φ : ℝ) - (θ : ℝ)| := by
                  apply mul_le_mul_of_nonneg_left _ hK
                  rw [abs_of_nonpos hφθle]
                  linarith
                have hsub : (0:ℝ) ≤ (w t θ : ℝ) - (w t₀ θ : ℝ) := by linarith [hge]
                rw [abs_of_nonneg hsub]
                exact lt_of_le_of_lt (le_trans hdiff hKφ) htail
            rw [Real.dist_eq]
            exact hsqueeze
      -- Transfer back to `Time`-valued continuity.
      have hT : Continuous (fun t : Time => w t θ) := by
        have h2 : Continuous (fun t : Time => Real.toNNReal (w t θ : ℝ)) :=
          continuous_real_toNNReal.comp hR
        simpa only [Real.toNNReal_coe] using h2
      exact hT.continuousOn
  exact gen _ hu hθ
