-- Prove2me | solution 1 for RegretMatching.Main.proposition
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:28:12.296548+00:00
-- url     : https://prove2.me/submissions/4dd75b97-a82d-4046-96dd-e9f8a7acd82d

import Mathlib
import Definitions.hex_59.hex_e8.Def_RegretMatching_Main_Setting

open MeasureTheory ProbabilityTheory Filter Topology

namespace RegretMatching.Main

theorem _root_.solution
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ i, S i) → ℝ) (x : ℕ → (∀ i, S i)) (ε : ℝ) (hε : 0 ≤ ε) :
    (∀ (i : ι) (j k : S i), j ≠ k → ∀ δ : ℝ, 0 < δ →
        ∀ᶠ t in atTop, regretR u (fun τ : Fin (t + 1) => x τ) i j k ≤ ε + δ) ↔
      (∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ t : ℕ, T < t →
        ∃ ψ : (∀ i, S i) → ℝ, IsCorrEq u ε ψ ∧ dist (empDist (fun τ : Fin t => x τ)) ψ < δ) := by
  classical
  let P := ∀ i, S i
  let gain (i : ι) (j k : S i) (p : (∀ i, S i) → ℝ) : ℝ :=
    ∑ s ∈ Finset.univ.filter (fun s : (∀ i, S i) => s i = j),
      p s * (u i (Function.update s i k) - u i s)
  have cont (i : ι) (j k : S i) : Continuous (gain i j k) := by
    dsimp [gain]
    fun_prop
  have groupSum {n : ℕ} (h : Fin n → P) (A : Finset P) (g : P → ℝ) :
      ∑ s ∈ A, empDist h s * g s =
        (1 / (n : ℝ)) * ∑ τ ∈ Finset.univ.filter (fun τ => h τ ∈ A), g (h τ) := by
    simp only [empDist, mul_assoc, ← Finset.mul_sum]
    congr 1
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_fiberwise_eq_sum_filter' Finset.univ A h g)
  let z (n : ℕ) := empDist (fun τ : Fin (n+1) => x τ)
  have mem (n : ℕ) : z n ∈ stdSimplex ℝ (∀ i, S i) := by
    constructor
    · intro s
      dsimp [z, empDist]
      positivity
    · have hg := groupSum (fun τ : Fin (n+1) => x τ) Finset.univ (fun _ => 1)
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      simpa [z, one_div, Nat.cast_add_one, hn] using hg
  have ident (n : ℕ) (i : ι) (j k : S i) :
      gain i j k (z n) = regretD u (fun τ : Fin (n+1) => x τ) i j k := by
    simpa [gain, z, regretD] using groupSum (fun τ : Fin (n+1) => x τ)
      (Finset.univ.filter (fun s : (∀ i, S i) => s i = j))
      (fun s => u i (Function.update s i k) - u i s)
  have compact := isCompact_stdSimplex ℝ (∀ i, S i)
  constructor
  · intro hr δ hδ
    suffices hh : ∃ N : ℕ, ∀ n ≥ N, ∃ p, IsCorrEq u ε p ∧ dist (z n) p < δ by
      obtain ⟨N, hN⟩ := hh
      refine ⟨N, ?_⟩
      intro t ht
      cases t with
      | zero => omega
      | succ n => exact hN n (by omega)
    by_contra! bad
    choose f hf hbad using bad
    have ft : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
    obtain ⟨p, hp, σ, hs, hlim⟩ := compact.tendsto_subseq (fun n => mem (f n))
    have fl : Tendsto (fun n => f (σ n)) atTop atTop := ft.comp hs.tendsto_atTop
    have ce : IsCorrEq u ε p := by
      refine ⟨hp, ?_⟩
      intro i j k
      change gain i j k p ≤ ε
      by_cases hj : j = k
      · subst k
        have hz : gain i j j p = 0 := by
          apply Finset.sum_eq_zero
          intro s hs'
          have hij := (Finset.mem_filter.mp hs').2
          simp [← hij]
        linarith
      · by_contra! hgt
        let η := (gain i j k p - ε) / 2
        have hη : 0 < η := by dsimp [η]; linarith
        have el := fl.eventually (hr i j k hj η hη)
        have gl : Tendsto (fun n => gain i j k (z (f (σ n)))) atTop (𝓝 (gain i j k p)) :=
          (cont i j k).continuousAt.tendsto.comp hlim
        have hb : gain i j k p ≤ ε + η := by
          apply le_of_tendsto gl
          filter_upwards [el] with n hn
          rw [ident]
          exact (le_max_left _ _).trans hn
        dsimp [η] at hb
        linarith
    have near : ∀ᶠ n in atTop, dist (z (f (σ n))) p < δ :=
      Metric.tendsto_nhds.mp hlim δ hδ
    obtain ⟨n, hn⟩ := near.exists
    exact (not_lt_of_ge (hbad (σ n) p ce)) hn
  · intro hc i j k _ δ hδ
    obtain ⟨r, hr, hmod⟩ := Metric.uniformContinuousOn_iff.mp
      (compact.uniformContinuousOn_of_continuous (cont i j k).continuousOn) δ hδ
    obtain ⟨N, hN⟩ := hc r hr
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨p, hp, hd⟩ := hN (n+1) (by omega)
    have close := hmod (z n) (mem n) p hp.1 hd
    rw [Real.dist_eq] at close
    have up := (abs_lt.mp close).2
    have base : gain i j k p ≤ ε := hp.2 i j k
    change max (regretD u _ i j k) 0 ≤ ε + δ
    rw [← ident n i j k, max_le_iff]
    constructor <;> linarith

end RegretMatching.Main
