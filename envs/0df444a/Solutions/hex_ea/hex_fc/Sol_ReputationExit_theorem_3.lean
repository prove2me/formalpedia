-- Prove2me | solution 1 for ReputationExit.theorem_3
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:26:15.901285+00:00
-- url     : https://prove2.me/submissions/8f55ca4f-7ab6-4c10-b8ad-f0f3b9b5c79e

import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted

set_option autoImplicit false

open Filter Set Topology ReputationExit



theorem solution : ¬ (∀ {n : ℕ} {A : Fin n → Type} {Y : Type} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cs : ℝ → G.toEnv.C)
    (hcs : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, G.toEnv.IsLowerStackelbergAction δ (cs δ))
    (hconn : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, G.ConnectedNash (cs δ)),
    (G.toEnv.AsymptoticStrictIC cs → ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      (∀ᶠ δ in 𝓝[<] (1 : ℝ), (G.toEnv.markovPayoffs (cs δ) δ p).Nonempty) ∧
      Tendsto (fun δ => |G.toEnv.lowerMarkov (cs δ) δ p - G.toEnv.lowerStackelberg δ|)
        (𝓝[<] (1 : ℝ)) (𝓝 0)) ∧
    (G.Monotone → G.NashZeroSingleValued → ¬ G.toEnv.AsymptoticWeakIC cs →
      ∃ ε > 0, ∃ᶠ q in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ),
        G.toEnv.markovPayoffs (cs q.1) q.1 q.2 = ∅ ∨
          ε ≤ |G.toEnv.lowerMarkov (cs q.1) q.1 q.2 - G.toEnv.lowerStackelberg q.1|)) := by
  intro h
  -- one short-run player with an empty action space
  let _ : MeasurableSpace PEmpty.{1} := borel _
  have _ : BorelSpace PEmpty.{1} := ⟨rfl⟩
  let A : Fin 1 → Type := fun _ => PEmpty.{1}
  let G : StageGame 1 A PUnit.{1} :=
    { C := {0}, zero_mem := rfl, u := fun _ _ _ => 0, v := fun _ _ => 0, f := fun _ _ => 1 / 2,
      ρ := fun _ _ _ => 1 }
  have hE : IsEmpty (MixedProfile A) := by
    constructor
    intro α
    have h1 := (α 0).2.measure_univ
    have : (Set.univ : Set (A 0)) = ∅ := Set.univ_eq_empty_iff.mpr (by
      change IsEmpty PEmpty; infer_instance)
    rw [this] at h1
    simp at h1
  have hA : ∀ a : (∀ i, A i), False := fun a => (a 0).elim
  have hG : G.Standing := by
    refine ⟨⟨Set.countable_singleton _, fun i => continuous_const, ⟨0, fun i a => (hA a).elim⟩,
      continuous_const, ⟨0, fun a => (hA a).elim⟩, fun a => (hA a).elim, fun a => (hA a).elim,
      fun c _ y => measurable_const⟩, fun a => (hA a).elim, ⟨1 / 2, by norm_num, continuous_const,
      fun a => (hA a).elim⟩⟩
  have hA1 : G.Assumption1 := fun a => (hA a).elim
  let cs : ℝ → G.toEnv.C := fun _ => ⟨0, rfl⟩
  have hcs : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, G.toEnv.IsLowerStackelbergAction δ (cs δ) := by
    intro δ _ d
    simp [Env.lowerResp, Set.eq_empty_of_isEmpty]
  have hconn : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, G.ConnectedNash (cs δ) := by
    intro δ _ β _
    rw [Set.eq_empty_of_isEmpty (G.toEnv.resp (G.toEnv.binary β (cs δ)))]
    exact isPreconnected_empty
  have hIC : G.toEnv.AsymptoticStrictIC cs :=
    ⟨0, by norm_num, fun δ _ _ β _ r _ => (hE.false r).elim⟩
  have hev := ((h G hG hA1 cs hcs hconn).1 hIC (1 / 2) ⟨by norm_num, by norm_num⟩).1
  obtain ⟨δ, hδ⟩ := hev.exists
  obtain ⟨x, σ, μ, hσ, _⟩ := hδ
  exact hE.false (σ.short [])
