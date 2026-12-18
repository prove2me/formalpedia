-- Prove2me | solution 1 for IntersubjGPT.proposition_S_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:53:47.480643+00:00
-- url     : https://prove2.me/submissions/e69bcff4-f717-45ea-8dfe-6ea1fdeaea13

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_23.hex_57.Def_IntersubjGPT_EVM

open IntersubjGPT

/-- Effects of a GPT form a convex set. -/
private lemma s9_effects_convex {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E)
    {a b : S → ℝ} (ha : a ∈ effects S) (hb : b ∈ effects S) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : t • a + (1 - t) • b ∈ effects S := by
  obtain ⟨haff, ha0, ha1⟩ := ha
  obtain ⟨hbff, hb0, hb1⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · intro s u r θ h0 h1 hr
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [haff s u r θ h0 h1 hr, hbff s u r θ h0 h1 hr]
    ring
  · intro r
    have h1 := ha0 r
    have h2 := hb0 r
    simp only [Pi.zero_apply] at h1 h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have : 0 ≤ 1 - t := by linarith
    positivity
  · intro r
    have h1 := ha1 r
    have h2 := hb1 r
    have h3 := ha0 r
    have h4 := hb0 r
    simp only [Pi.one_apply, Pi.zero_apply] at h1 h2 h3 h4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    have : 0 ≤ 1 - t := by linarith
    nlinarith

open Classical in
/-- The pushforward of an EVM along a measurable map is an EVM. -/
private lemma s9_push_evm {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (B : Set X → S → ℝ)
    (hB : B ∈ EVMs (effects S) 1 (gptEval S) X) (f : X → Y) (hf : Measurable f) :
    (fun W : Set Y => if MeasurableSet W then B (f ⁻¹' W) else 0) ∈
      EVMs (effects S) 1 (gptEval S) Y := by
  classical
  obtain ⟨hB1, _, hB3, hB4⟩ := hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W hW
    simp only [if_pos hW]
    exact hB1 _ (hf hW)
  · intro W hW
    simp only [if_neg hW]
  · simp only [MeasurableSet.univ, if_true, Set.preimage_univ]
    exact hB3
  · intro U hU hdisj s
    have hsum := hB4 (fun n => f ⁻¹' U n) (fun n => hf (hU n))
      (fun i j hij => Disjoint.preimage f (hdisj hij)) s
    have e1 : (fun n => gptEval S s (if MeasurableSet (U n) then B (f ⁻¹' U n) else 0)) =
        fun n => gptEval S s (B (f ⁻¹' U n)) := by
      funext n; rw [if_pos (hU n)]
    rw [e1]
    beta_reduce
    rw [if_pos (MeasurableSet.iUnion hU), Set.preimage_iUnion]
    exact hsum

/-- Part (i): if the mixture `t A + (1 - t) B` is intersubjective, so is `A`. -/
private lemma s9_part1 {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E)
    {X : Type*} [MeasurableSpace X] (A B : Set X → S → ℝ)
    (hB : B ∈ EVMs (effects S) 1 (gptEval S) X) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (h : IsIntersubjectiveEVM (effects S) 1 (gptEval S) (mixture t A B)) :
    IsIntersubjectiveEVM (effects S) 1 (gptEval S) A := by
  classical
  intro D hD U₁ U₂ hU₁ hU₂
  obtain ⟨⟨hD1, hD2, hD3, hD4⟩, hDm1, hDm2⟩ := hD
  -- the canonical joint measurement of `B` with itself
  let dg : X → X × X := fun x => (x, x)
  have hdg : Measurable dg := measurable_id.prodMk measurable_id
  let Δ : Set (X × X) → S → ℝ := fun W => if MeasurableSet W then B (dg ⁻¹' W) else 0
  have hΔ : Δ ∈ EVMs (effects S) 1 (gptEval S) (X × X) := s9_push_evm S B hB dg hdg
  obtain ⟨hΔ1, hΔ2, hΔ3, hΔ4⟩ := hΔ
  have hΔW : ∀ W, MeasurableSet W → Δ W = B (dg ⁻¹' W) := fun W hW => if_pos hW
  -- the mixed joint measurement
  let D' : Set (X × X) → S → ℝ := fun W => t • D W + (1 - t) • Δ W
  have hD' : D' ∈ JMevm (effects S) 1 (gptEval S) (mixture t A B) (mixture t A B) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro W hW
      exact s9_effects_convex S (hD1 W hW) (hΔ1 W hW) ht0.le ht1
    · intro W hW
      simp only [D', hD2 W hW, hΔ2 W hW, smul_zero, add_zero]
    · simp only [D', hD3, hΔ3]
      rw [← add_smul]
      simp
    · intro U hU hdisj s
      have h1 := hD4 U hU hdisj s
      have h2 := hΔ4 U hU hdisj s
      simp only [gptEval] at h1 h2 ⊢
      simp only [D', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (h1.mul_left t).add (h2.mul_left (1 - t))
    · intro U hU
      have hpre : dg ⁻¹' (U ×ˢ Set.univ) = U := by ext x; simp [dg]
      simp only [D', mixture, hDm1 U hU, hΔW _ (hU.prod MeasurableSet.univ), hpre]
    · intro W hW
      have hpre : dg ⁻¹' (Set.univ ×ˢ W) = W := by ext x; simp [dg]
      simp only [D', mixture, hDm2 W hW, hΔW _ (MeasurableSet.univ.prod hW), hpre]
  have key := h D' hD' U₁ U₂ hU₁ hU₂
  have hpre : dg ⁻¹' (U₁ ×ˢ U₂) = U₁ ∩ U₂ := by ext x; simp [dg]
  simp only [D', mixture, hΔW _ (hU₁.prod hU₂), hpre] at key
  have key' : t • D (U₁ ×ˢ U₂) = t • A (U₁ ∩ U₂) := add_right_cancel key
  exact smul_right_injective _ ht0.ne' key'

theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [MeasurableSpace X] (A B : Set X → Sys.S → ℝ)
    (hA : A ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) X) (hB : B ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) X) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (IsIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) (mixture t A B) → IsIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) A) ∧
      (IsCompletelyIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) (mixture t A B) →
        IsCompletelyIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) A) := by
  classical
  refine ⟨s9_part1 Sys.S A B hB t ht0 ht1, ?_⟩
  intro hmix Y _ A' hA' hcg
  obtain ⟨π, hπ, hπA⟩ := hcg
  -- the coarse-graining of `B` along the same map
  let B' : Set Y → Sys.S → ℝ := fun W => if MeasurableSet W then B (π ⁻¹' W) else 0
  have hB' : B' ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) Y := s9_push_evm Sys.S B hB π hπ
  have hB'W : ∀ W, MeasurableSet W → B' W = B (π ⁻¹' W) := fun W hW => if_pos hW
  -- the mixture of the coarse-grainings is an EVM
  have hmix' : mixture t A' B' ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) Y := by
    obtain ⟨hA1, hA2, hA3, hA4⟩ := hA'
    obtain ⟨hB1, hB2, hB3, hB4⟩ := hB'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro W hW
      exact s9_effects_convex Sys.S (hA1 W hW) (hB1 W hW) ht0.le ht1
    · intro W hW
      simp only [mixture, hA2 W hW, hB2 W hW, smul_zero, add_zero]
    · simp only [mixture, hA3, hB3]
      rw [← add_smul]
      simp
    · intro U hU hdisj s
      have h1 := hA4 U hU hdisj s
      have h2 := hB4 U hU hdisj s
      simp only [gptEval] at h1 h2 ⊢
      simp only [mixture, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (h1.mul_left t).add (h2.mul_left (1 - t))
  -- it is a coarse-graining of `t A + (1 - t) B`
  have hcg' : IsCoarseGrainingEVM (mixture t A B) (mixture t A' B') := by
    refine ⟨π, hπ, fun W hW => ?_⟩
    simp only [mixture, hπA W hW, hB'W W hW]
  have hIS := hmix Y (mixture t A' B') hmix' hcg'
  exact s9_part1 Sys.S A' B' hB' t ht0 ht1 hIS
