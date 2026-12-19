-- Prove2me | solution 1 for ReputationExit.stackelberg_set_moves_with_patience
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:58:44.276652+00:00
-- url     : https://prove2.me/submissions/9c1c1f27-e1c6-44fd-84a3-388715291c9c

import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted

set_option autoImplicit false



namespace ReputationExit.SMPAux

open Filter Topology ReputationExit

/-- Survival probability induced by the commitment `c` (the `1/10` at `c = 0` keeps it positive). -/
noncomputable def s (c : ℝ) : ℝ := if c = 0 then 1 / 10 else c

/-- The example environment: `C = [0,1]`, the short-run reply to `c` yields survival `s(c)`,
survival does not depend on the long-run action, and the stage payoff is `v = 1 - c`. -/
noncomputable def env : Env ℝ Unit where
  C := Set.Icc 0 1
  zero_mem := ⟨le_refl 0, zero_le_one⟩
  resp γ := {r | ∃ c, γ c ≠ 0 ∧ r = s c}
  surv r _ := r
  pay r c := r * (1 - (c : ℝ))
  sig _ _ _ := 1
  survSig r _ _ := r

lemma s_mem (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) : 0 < s c ∧ s c ≤ 1 := by
  unfold s
  split_ifs with h
  · norm_num
  · exact ⟨lt_of_le_of_ne hc.1 (Ne.symm h), hc.2⟩

lemma resp_pure (c : env.C) : env.resp (PMF.pure c) = {s c} := by
  ext r
  simp only [env, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have h : (d : env.C) = c :=
      (PMF.mem_support_pure_iff c d).1 ((PMF.mem_support_iff (PMF.pure c) d).2 hd)
    rw [h]
  · rintro rfl
    exact ⟨c, (PMF.mem_support_iff (PMF.pure c) c).1 ((PMF.mem_support_pure_iff c c).2 rfl), rfl⟩

lemma lowerResp_eq (δ : ℝ) (c : env.C) :
    env.lowerResp δ c = s c * (1 - (c : ℝ)) / (1 - δ * s c) := by
  unfold Env.lowerResp
  rw [resp_pure, Set.image_singleton, csInf_singleton]
  rfl

/-- The key inequality: `W(c) ≤ 1/(1+u)²` with equality iff `c = 1/(1+u)`, `u = √(1-δ)`. -/
lemma key (δ c : ℝ) (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    1 / (1 + Real.sqrt (1 - δ)) ^ 2 - c * (1 - c) / (1 - δ * c) =
      (1 - (1 + Real.sqrt (1 - δ)) * c) ^ 2 /
        ((1 + Real.sqrt (1 - δ)) ^ 2 * (1 - δ * c)) := by
  set u := Real.sqrt (1 - δ) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 1 - δ := Real.sq_sqrt (by linarith [hδ.2])
  have h1 : 0 < 1 - δ * c := by nlinarith [hδ.1, hδ.2, hc.1, hc.2]
  have h2 : 0 < (1 + u) ^ 2 := by positivity
  rw [div_sub_div _ _ h2.ne' h1.ne', div_eq_div_iff (mul_ne_zero h2.ne' h1.ne')
    (mul_ne_zero h2.ne' h1.ne')]
  have hδ' : δ = 1 - u ^ 2 := by linarith
  rw [hδ']
  ring

lemma cstar_mem (δ : ℝ) (hδ : δ ∈ Set.Ico (0 : ℝ) 1) :
    1 / (1 + Real.sqrt (1 - δ)) ∈ Set.Ioc (0 : ℝ) 1 := by
  have hu0 : 0 ≤ Real.sqrt (1 - δ) := Real.sqrt_nonneg _
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]; linarith

lemma value_cstar (δ : ℝ) (hδ : δ ∈ Set.Ico (0 : ℝ) 1) :
    s (1 / (1 + Real.sqrt (1 - δ))) * (1 - 1 / (1 + Real.sqrt (1 - δ))) /
        (1 - δ * s (1 / (1 + Real.sqrt (1 - δ)))) = 1 / (1 + Real.sqrt (1 - δ)) ^ 2 := by
  have hm := cstar_mem δ hδ
  have hs : s (1 / (1 + Real.sqrt (1 - δ))) = 1 / (1 + Real.sqrt (1 - δ)) := by
    unfold s; rw [if_neg hm.1.ne']
  rw [hs]
  have := key δ _ hδ hm
  have hz : 1 - (1 + Real.sqrt (1 - δ)) * (1 / (1 + Real.sqrt (1 - δ))) = 0 := by
    have : (0 : ℝ) < 1 + Real.sqrt (1 - δ) := by positivity
    field_simp; ring
  rw [hz, zero_pow two_ne_zero, zero_div] at this
  linarith

lemma value_le (δ : ℝ) (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    s c * (1 - c) / (1 - δ * s c) ≤ 1 / (1 + Real.sqrt (1 - δ)) ^ 2 ∧
    (s c * (1 - c) / (1 - δ * s c) = 1 / (1 + Real.sqrt (1 - δ)) ^ 2 →
      c = 1 / (1 + Real.sqrt (1 - δ))) := by
  have hu0 : 0 ≤ Real.sqrt (1 - δ) := Real.sqrt_nonneg _
  have hu1 : Real.sqrt (1 - δ) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith [hδ.1]
  have hquarter : 1 / 4 ≤ 1 / (1 + Real.sqrt (1 - δ)) ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  by_cases h0 : c = 0
  · subst h0
    have hs : s 0 = 1 / 10 := by unfold s; simp
    rw [hs]
    have hlt : 1 / 10 * (1 - 0) / (1 - δ * (1 / 10)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by nlinarith [hδ.2]) (by norm_num)]; nlinarith [hδ.1, hδ.2]
    refine ⟨by linarith, fun h => ?_⟩
    linarith
  · have hc' : c ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hc.1 (Ne.symm h0), hc.2⟩
    have hs : s c = c := by unfold s; rw [if_neg h0]
    rw [hs]
    have hk := key δ c hδ hc'
    have h1 : 0 < 1 - δ * c := by nlinarith [hδ.1, hδ.2, hc'.1, hc'.2]
    have hden : 0 < (1 + Real.sqrt (1 - δ)) ^ 2 * (1 - δ * c) := by positivity
    have hnn : 0 ≤ (1 - (1 + Real.sqrt (1 - δ)) * c) ^ 2 /
        ((1 + Real.sqrt (1 - δ)) ^ 2 * (1 - δ * c)) := div_nonneg (sq_nonneg _) hden.le
    refine ⟨by linarith, fun h => ?_⟩
    have hz : (1 - (1 + Real.sqrt (1 - δ)) * c) ^ 2 /
        ((1 + Real.sqrt (1 - δ)) ^ 2 * (1 - δ * c)) = 0 := by linarith
    rw [div_eq_zero_iff] at hz
    rcases hz with hz | hz
    · have : 1 - (1 + Real.sqrt (1 - δ)) * c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hz
      have hp : (0 : ℝ) < 1 + Real.sqrt (1 - δ) := by positivity
      field_simp
      linarith
    · linarith

lemma set_eq (δ : ℝ) (hδ : δ ∈ Set.Ico (0 : ℝ) 1) :
    env.stackelbergSet δ = {1 / (1 + Real.sqrt (1 - δ))} := by
  have hm := cstar_mem δ hδ
  let cs : env.C := ⟨1 / (1 + Real.sqrt (1 - δ)), ⟨hm.1.le, hm.2⟩⟩
  ext x
  simp only [Env.stackelbergSet, Env.stackelbergActions, Env.IsLowerStackelbergAction,
    Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have h1 := hc cs
    rw [lowerResp_eq, lowerResp_eq] at h1
    have hv := value_cstar δ hδ
    have hle := value_le δ hδ c c.2
    exact hle.2 (le_antisymm hle.1 (by
      have : s (cs : ℝ) * (1 - (cs : ℝ)) / (1 - δ * s cs) = 1 / (1 + Real.sqrt (1 - δ)) ^ 2 := hv
      linarith))
  · rintro rfl
    refine ⟨cs, fun d => ?_, rfl⟩
    rw [lowerResp_eq, lowerResp_eq]
    have hv : s (cs : ℝ) * (1 - (cs : ℝ)) / (1 - δ * s cs) = 1 / (1 + Real.sqrt (1 - δ)) ^ 2 :=
      value_cstar δ hδ
    rw [hv]
    exact (value_le δ hδ d d.2).1

theorem main :
    ∃ E : Env ℝ Unit, E.C = Set.Icc 0 1 ∧
      (∀ γ : PMF E.C, ∀ r ∈ E.resp γ, 0 < r ∧ r ≤ 1 ∧ (∀ c : E.C, E.surv r c = r) ∧
        ∀ m : ℝ, 0 ≤ m → ∀ d : E.C, d ≠ E.zero →
          E.pay r d + m * E.surv r d < E.pay r E.zero + m * E.surv r E.zero) ∧
      (∀ c : E.C, (E.resp (PMF.pure c)).Nonempty) ∧
      (∀ δ ∈ Set.Ico (0 : ℝ) 1, E.stackelbergSet δ = {1 / (1 + Real.sqrt (1 - δ))}) ∧
      StrictMonoOn (fun δ : ℝ => 1 / (1 + Real.sqrt (1 - δ))) (Set.Icc 0 1) ∧
      ∀ Ω : Set ℝ, Ω.Finite → ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ c ∈ Ω, c ∉ E.stackelbergSet δ := by
  refine ⟨env, rfl, ?_, ?_, set_eq, ?_, ?_⟩
  · rintro γ r ⟨c, _, rfl⟩
    have hm := s_mem c c.2
    refine ⟨hm.1, hm.2, fun _ => rfl, fun m hm0 d hd => ?_⟩
    show s c * (1 - (d : ℝ)) + m * s c < s c * (1 - ((env.zero : env.C) : ℝ)) + m * s c
    have hz : ((env.zero : env.C) : ℝ) = 0 := rfl
    have hd0 : (0 : ℝ) < d := by
      rcases lt_or_eq_of_le d.2.1 with h | h
      · exact h
      · exact absurd (Subtype.ext h.symm) hd
    rw [hz]
    nlinarith [hm.1]
  · intro c
    rw [resp_pure]; exact Set.singleton_nonempty _
  · intro a ha b hb hab
    simp only
    have h1 : Real.sqrt (1 - b) < Real.sqrt (1 - a) :=
      Real.sqrt_lt_sqrt (by linarith [hb.2]) (by linarith)
    have h0 : 0 ≤ Real.sqrt (1 - b) := Real.sqrt_nonneg _
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · intro Ω hΩ
    have hev : ∀ᶠ δ in 𝓝[<] (1 : ℝ), δ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
    have hcont : Tendsto (fun δ : ℝ => 1 / (1 + Real.sqrt (1 - δ))) (𝓝[<] 1) (𝓝 1) := by
      have : ContinuousAt (fun δ : ℝ => 1 / (1 + Real.sqrt (1 - δ))) 1 := by
        apply ContinuousAt.div continuousAt_const (by fun_prop)
        have : (0 : ℝ) ≤ Real.sqrt (1 - 1) := Real.sqrt_nonneg _
        linarith
      have h := this.tendsto
      simp only [sub_self, Real.sqrt_zero, add_zero, div_one] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine (Filter.eventually_all_finite hΩ).2 fun ω _ => ?_
    by_cases hω : ω < 1
    · filter_upwards [hev, hcont.eventually (lt_mem_nhds hω)] with δ hδ hlt hmem
      rw [set_eq δ ⟨hδ.1.le, hδ.2⟩, Set.mem_singleton_iff] at hmem
      linarith
    · push Not at hω
      filter_upwards [hev] with δ hδ hmem
      rw [set_eq δ ⟨hδ.1.le, hδ.2⟩, Set.mem_singleton_iff] at hmem
      have hpos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.2 (by linarith [hδ.2])
      have : 1 / (1 + Real.sqrt (1 - δ)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      linarith

end ReputationExit.SMPAux


open ReputationExit Filter Topology in
theorem solution :
    ∃ E : Env ℝ Unit, E.C = Set.Icc 0 1 ∧
      (∀ γ : PMF E.C, ∀ r ∈ E.resp γ, 0 < r ∧ r ≤ 1 ∧ (∀ c : E.C, E.surv r c = r) ∧
        ∀ m : ℝ, 0 ≤ m → ∀ d : E.C, d ≠ E.zero →
          E.pay r d + m * E.surv r d < E.pay r E.zero + m * E.surv r E.zero) ∧
      (∀ c : E.C, (E.resp (PMF.pure c)).Nonempty) ∧
      (∀ δ ∈ Set.Ico (0 : ℝ) 1, E.stackelbergSet δ = {1 / (1 + Real.sqrt (1 - δ))}) ∧
      StrictMonoOn (fun δ : ℝ => 1 / (1 + Real.sqrt (1 - δ))) (Set.Icc 0 1) ∧
      ∀ Ω : Set ℝ, Ω.Finite → ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ c ∈ Ω, c ∉ E.stackelbergSet δ :=
  ReputationExit.SMPAux.main
