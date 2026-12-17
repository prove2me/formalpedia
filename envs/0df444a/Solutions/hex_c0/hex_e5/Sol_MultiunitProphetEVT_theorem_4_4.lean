-- Prove2me | solution 1 for MultiunitProphetEVT.theorem_4_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:53:07.025505+00:00
-- url     : https://prove2.me/submissions/02f11d12-981c-4d69-8b60-30f55178609a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue
import Theorems.hex_13.hex_45.Thm_MultiunitProphetEVT_proposition_6_3
import Theorems.hex_a1.hex_9e.Thm_MultiunitProphetEVT_proposition_6_4
import Theorems.hex_a7.hex_84.Thm_MultiunitProphetEVT_proposition_6_5
import Theorems.hex_9c.hex_fd.Thm_MultiunitProphetEVT_proposition_6_7
import Theorems.hex_0f.hex_83.Thm_MultiunitProphetEVT_proposition_6_8
import Theorems.hex_9b.hex_2e.Thm_MultiunitProphetEVT_proposition_6_9
import Theorems.hex_54.hex_64.Thm_MultiunitProphetEVT_exists_isVSeq
import Theorems.hex_87.hex_fc.Thm_MultiunitProphetEVT_U_eventually_pos
import Theorems.hex_be.hex_ca.Thm_MultiunitProphetEVT_rightEndpoint_of_neg
import Theorems.hex_50.hex_d7.Thm_MultiunitProphetEVT_U_tendsto_atTop_of_pos
import Theorems.hex_9d.hex_26.Thm_MultiunitProphetEVT_regret_constant

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-- `IsVSeq` determines `v k` for `k ≥ 1`. -/
private lemma isVSeq_unique {γ : ℝ} {v v' : ℕ → ℝ} (hv : IsVSeq γ v) (hv' : IsVSeq γ v') :
    ∀ k : ℕ, 1 ≤ k → v k = v' k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [hv.1, hv'.1]
  | succ k hk ih =>
    obtain ⟨hpos', hroot'⟩ := hv'.2 (k + 1) (by omega)
    obtain ⟨-, hroot⟩ := hv.2 (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hpos' hroot' hroot
    have hx := (hroot' (v' (k + 1) - v' k) hpos').mpr rfl
    have hx' : (v' (k + 1) - v' k) ^ (1 / γ) + v k * (v' (k + 1) - v' k) ^ (1 / γ - 1) - 1 = 0 := by
      rw [ih]; exact hx
    have := (hroot (v' (k + 1) - v' k) hpos').mp hx'
    linarith

theorem solution :
    ∃ c : ℝ → ℝ, (∀ γ : ℝ, γ ∈ Ioo (0 : ℝ) 1 → 0 < c γ) ∧ (∀ γ : ℝ, γ ≤ 0 → c γ = 0) ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Iio 0) = 0 →
        Continuous (fun x : ℝ => cdf μ x) → Integrable (fun x : ℝ => x) μ →
        ∀ γ : ℝ, BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ) → (γ ∈ Ioo (0 : ℝ) 1 ∨ γ ≤ 0) →
          (∃ ℓ : ℕ → ℝ,
            (∀ k : ℕ, 1 ≤ k →
              Tendsto (fun n : ℕ => (dpVal μ n k - ceVal μ n k) / ((k : ℝ) ^ (-γ) * U μ n))
                atTop (nhds (ℓ k))) ∧
            Tendsto ℓ atTop (nhds (c γ))) ∧
          (γ ∈ Ioo (0 : ℝ) 1 → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
            Tendsto (fun n : ℕ => dpVal μ n k - ceVal μ n k) atTop atTop) := by
  classical
  -- the limiting sequence attached to an index γ
  let seq : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun γ v k => (k : ℝ) ^ γ * (v k / (1 - γ) ^ γ - wSeq γ k)
  let c : ℝ → ℝ := fun γ =>
    if h : γ ∈ Ioo (0 : ℝ) 1 ∧ ∃ v : ℕ → ℝ, IsVSeq γ v then
      limUnder atTop (seq γ h.2.choose) else 0
  -- the key facts about `c`
  have hc : ∀ γ : ℝ, γ ∈ Ioo (0 : ℝ) 1 → ∀ v : ℕ → ℝ, IsVSeq γ v →
      0 < c γ ∧ Tendsto (seq γ v) atTop (nhds (c γ)) := by
    intro γ hγ v hv
    have hex : ∃ v : ℕ → ℝ, IsVSeq γ v := ⟨v, hv⟩
    have hh : γ ∈ Ioo (0 : ℝ) 1 ∧ ∃ v : ℕ → ℝ, IsVSeq γ v := ⟨hγ, hex⟩
    have hcv : c γ = limUnder atTop (seq γ hh.2.choose) := by
      simp only [c, dif_pos hh]
    obtain ⟨L, hL0, hL⟩ := regret_constant γ hγ hh.2.choose hh.2.choose_spec
    rw [hcv, hL.limUnder_eq]
    refine ⟨hL0, hL.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [seq]
    rw [isVSeq_unique hh.2.choose_spec hv k hk]
  refine ⟨c, ?_, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨v, hv⟩ := exists_isVSeq γ hγ
    exact (hc γ hγ v hv).1
  · intro γ hγ
    have : ¬ (γ ∈ Ioo (0 : ℝ) 1 ∧ ∃ v : ℕ → ℝ, IsVSeq γ v) := fun h => by
      linarith [h.1.1]
    simp only [c, dif_neg this]
  · intro μ _ hμ hcont hmean γ hD hγ
    have hUpos := U_eventually_pos μ hμ γ hD
    rcases hγ with hγ | hγ
    · -- Fréchet case
      obtain ⟨v, hv, hdp⟩ := proposition_6_3 μ hμ γ hγ hD
      have hlim : ∀ k : ℕ, 1 ≤ k →
          Tendsto (fun n : ℕ => (dpVal μ n k - ceVal μ n k) / ((k : ℝ) ^ (-γ) * U μ n))
            atTop (nhds (seq γ v k)) := by
        intro k hk
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
        have hce := proposition_6_7 μ hμ hcont γ hγ hD k hk
        have hdiff : (fun n : ℕ => (dpVal μ n k - ceVal μ n k) -
            (v k / (1 - γ) ^ γ - wSeq γ k) * U μ n) =o[atTop] (fun n : ℕ => U μ n) :=
          ((hdp k hk).sub hce).congr_left (fun n => by ring)
        have h1 := (hdiff.tendsto_div_nhds_zero).add_const (v k / (1 - γ) ^ γ - wSeq γ k)
        rw [zero_add] at h1
        have h2 := h1.mul_const ((k : ℝ) ^ γ)
        have hseq : seq γ v k = (v k / (1 - γ) ^ γ - wSeq γ k) * (k : ℝ) ^ γ := by
          simp only [seq]; ring
        rw [hseq]
        refine h2.congr' ?_
        filter_upwards [hUpos] with n hn
        have hkp : (0 : ℝ) < (k : ℝ) ^ γ := Real.rpow_pos_of_pos hk0 γ
        rw [Real.rpow_neg hk0.le]
        field_simp
        ring
      obtain ⟨hcpos, hcl⟩ := hc γ hγ v hv
      refine ⟨⟨seq γ v, hlim, hcl⟩, fun _ => ?_⟩
      -- divergence
      have hev : ∀ᶠ k : ℕ in atTop, 0 < seq γ v k ∧ 1 ≤ k :=
        (hcl.eventually (lt_mem_nhds hcpos)).and (eventually_ge_atTop 1)
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
      refine ⟨k₀, fun k hk => ?_⟩
      obtain ⟨hpos, hk1⟩ := hk₀ k hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      have hUinf := U_tendsto_atTop_of_pos μ γ hγ.1 hD
      have hscale : Tendsto (fun n : ℕ => (k : ℝ) ^ (-γ) * U μ n) atTop atTop :=
        hUinf.const_mul_atTop (Real.rpow_pos_of_pos hk0 _)
      have := (hlim k hk1).pos_mul_atTop hpos hscale
      refine this.congr' ?_
      filter_upwards [hUpos] with n hn
      have : (k : ℝ) ^ (-γ) * U μ n ≠ 0 := (mul_pos (Real.rpow_pos_of_pos hk0 _) hn).ne'
      field_simp
    · -- γ ≤ 0: the limit is 0
      have hc0 : c γ = 0 := by
        have : ¬ (γ ∈ Ioo (0 : ℝ) 1 ∧ ∃ v : ℕ → ℝ, IsVSeq γ v) := fun h => by
          linarith [h.1.1]
        simp only [c, dif_neg this]
      refine ⟨⟨fun _ => 0, fun k hk => ?_, by rw [hc0]; exact tendsto_const_nhds⟩,
        fun h => absurd h.1 (not_lt.mpr hγ)⟩
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      rcases hγ.lt_or_eq with hneg | hzero
      · obtain ⟨xs, hxs0, hxs, hUlim⟩ := rightEndpoint_of_neg μ hμ γ hneg hD
        obtain ⟨v, -, hdp⟩ := proposition_6_4 μ hμ γ hneg hD xs hxs
        have hce := (proposition_6_8 μ hμ hcont γ hneg hD xs hxs k hk).1
        have he : Tendsto (fun n : ℕ => xs - U μ n) atTop (nhds 0) := by
          have := (tendsto_const_nhds (x := xs)).sub hUlim
          rwa [sub_self] at this
        have hdpl : Tendsto (fun n : ℕ => dpVal μ n k) atTop (nhds (k * xs)) := by
          have h1 : Tendsto (fun n : ℕ => dpVal μ n k - (k * xs - v k / (1 - γ) ^ γ * (xs - U μ n)))
              atTop (nhds 0) := (hdp k hk).trans_tendsto he
          have h2 := h1.add ((tendsto_const_nhds (x := (k : ℝ) * xs)).sub
            (he.const_mul (v k / (1 - γ) ^ γ)))
          simp only [zero_add, mul_zero, sub_zero, sub_add_cancel] at h2
          exact h2
        have hnum := hdpl.sub hce
        rw [sub_self] at hnum
        have hden : Tendsto (fun n : ℕ => (k : ℝ) ^ (-γ) * U μ n) atTop
            (nhds ((k : ℝ) ^ (-γ) * xs)) := hUlim.const_mul _
        have := hnum.div hden (mul_pos (Real.rpow_pos_of_pos hk0 _) hxs0).ne'
        rwa [zero_div] at this
      · subst hzero
        have hdp := proposition_6_5 μ hμ hD k hk
        have hce := proposition_6_9 μ hμ hcont hD k hk
        have hdiff : (fun n : ℕ => dpVal μ n k - ceVal μ n k) =o[atTop] (fun n : ℕ => U μ n) :=
          (hdp.sub hce).congr_left (fun n => by ring)
        have := hdiff.tendsto_div_nhds_zero
        refine this.congr' ?_
        filter_upwards with n
        simp [Real.rpow_zero]
