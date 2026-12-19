-- Prove2me | solution 1 for ReputationExit.lemma_1_discounted
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:12:48.734197+00:00
-- url     : https://prove2.me/submissions/30d44a9b-46aa-43dd-9c81-a0838abcd8f5

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false

open Set Filter Topology ReputationExit

theorem solution {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (δ : ℝ) (cstar : G.toEnv.C)
    (p : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (σ : G.toEnv.Strategy) (μ : G.toEnv.History → ℝ)
    (hσ : G.toEnv.IsSequentialEquilibrium cstar δ p σ μ) :
    ∀ h : G.toEnv.History, (∃ yc ∈ h, yc.2 ≠ cstar) → μ h = 1 := by
  intro h ⟨yc, hyc, hne⟩
  obtain ⟨τn, hpos, -, hlim⟩ := hσ.2.2.2.2
  -- the committed type cannot generate `h`
  have hcom : G.toEnv.actionLik (Env.committed cstar) h = 0 := by
    obtain ⟨s, hs⟩ := List.mem_iff_get.mp hyc
    unfold Env.actionLik
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    simp only [Env.committed, hs]
    rw [PMF.pure_apply, if_neg hne]
    simp
  -- every tremble generates `h` with positive probability
  have hL : ∀ k, 0 < G.toEnv.actionLik (τn k) h := by
    intro k
    unfold Env.actionLik
    apply Finset.prod_pos
    intro s _
    exact ENNReal.toReal_pos (hpos k _ _).ne' (PMF.apply_ne_top _ _)
  have hconst : ∀ k, G.toEnv.actionPosterior p (τn k) cstar h = 1 := by
    intro k
    unfold Env.actionPosterior
    rw [hcom, mul_zero, add_zero]
    exact div_self (mul_pos hp.1 (hL k)).ne'
  have := hlim h
  simp only [hconst] at this
  exact (tendsto_nhds_unique this tendsto_const_nhds)
