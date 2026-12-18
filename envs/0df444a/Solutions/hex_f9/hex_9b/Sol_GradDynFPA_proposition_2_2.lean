-- Prove2me | solution 1 for GradDynFPA.proposition_2_2
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:30:57.541639+00:00
-- url     : https://prove2.me/submissions/6d429faf-a07d-462b-922c-cfe686ec0606

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_13.hex_f2.Def_GradDynFPA_IsOGARun

universe u

open GradDynFPA Finset

/-- On a one-player game with a single action, every mixed profile is the constant `1`. -/
lemma dis22_mem {κ : Type*} [Fintype κ] {x : Profile (fun _ : κ => PUnit.{u+1})}
    (hx : x ∈ mixedProfiles (fun _ : κ => PUnit.{u+1})) (i : κ) (a : PUnit.{u+1}) :
    x i a = 1 := by
  have h := (hx i).2
  simpa using h

lemma dis22_pgrad_const {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (c : ℝ) (y : Profile A) :
    pgrad (fun _ : Profile A => c) y = 0 := by
  funext i a
  simp [pgrad]

theorem solution : ¬ (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ i, A i) → ℝ)
    {I : Type} [Fintype I] [DecidableEq I] (blk : ι → Option I)
    (hb : (β : I) → Profile (fun i : {i // blk i = some β} => A i.1) → ℝ)
    (Gh Lh : I → ℝ) (G : ι → ℝ) (q : Profile A → ℝ) (γ : ℝ)
    (htan : ∀ β, IsTangentialP (hb β))
    (hlip : ∀ β, IsLipDiffP (hb β) (Lh β))
    (hGh : ∀ β, ∀ y ∈ mixedProfiles (fun i : {i // blk i = some β} => A i.1),
      pl2 (pgrad (hb β) y) ≤ Gh β)
    (hG : ∀ i, ∀ x ∈ mixedProfiles A, l2 (utilGrad u i x) ≤ G i)
    (hLyap : ∀ x ∈ mixedProfiles A,
      q x ≤ γ + rate u (fun z => ∑ β, hb β (fun i => z i.1)) x)
    (T : ℕ) (hT : 1 ≤ T) (η : I → ℕ → ℝ) (x : ℕ → Profile A)
    (hrun : IsOGARun u blk η T x),
    (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, q (x t) ≤
      γ + ∑ β, (1 / (T : ℝ)) * (1 / η β T + ∑ t ∈ Icc 1 T, η β t) *
        (2 * ((univ.filter (fun i => blk i = some β)).card : ℝ) * Gh β +
          2 * Lh β * (∑ i ∈ univ.filter (fun i => blk i = some β), G i) ^ 2)) := by
  intro H
  have key := @H PUnit _ _ (fun _ => PUnit) _ _ (fun _ _ => 0) PUnit _ _
    (fun _ => some PUnit.unit) (fun _ _ => 0) (fun _ => 0) (fun _ => -1) (fun _ => 1)
    (fun _ => 0) 0 ?_ ?_ ?_ ?_ ?_ 1 le_rfl (fun _ _ => 1) (fun _ _ _ => 1) ?_
  · norm_num at key
  · -- tangential
    intro β y hy
    refine ⟨differentiableAt_const _, ?_⟩
    rw [dis22_pgrad_const]
    exact subset_closure ⟨y, hy, 0, le_rfl, by simp⟩
  · -- Lipschitz with negative modulus (the simplex is a single point)
    intro β
    refine ⟨fun _ _ => differentiableAt_const _, ?_⟩
    intro y hy z hz
    rw [dis22_pgrad_const, dis22_pgrad_const]
    simp only [pl2, Pi.sub_apply, dis22_mem hy, dis22_mem hz, sub_self]
    simp
  · intro β y _
    rw [dis22_pgrad_const]
    simp [pl2]
  · intro i x _
    simp [l2, utilGrad]
  · intro x _
    simp [rate, dis22_pgrad_const]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro t _ i
      refine ⟨fun a => by norm_num, by simp⟩
    · intro β t _; norm_num
    · intro β s _ t _ _; norm_num
    · intro i β _ t _
      refine ⟨⟨fun a => by norm_num, by simp⟩, ?_⟩
      intro q hq
      have : q = fun _ => 1 := by
        funext a
        have h := hq.2
        simpa using h
      subst this
      exact le_rfl

/-- local check mirroring the server: the solution refutes the target at universe 0 -/
example (H : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ i, A i) → ℝ)
    {I : Type} [Fintype I] [DecidableEq I] (blk : ι → Option I)
    (hb : (β : I) → Profile (fun i : {i // blk i = some β} => A i.1) → ℝ)
    (Gh Lh : I → ℝ) (G : ι → ℝ) (q : Profile A → ℝ) (γ : ℝ)
    (htan : ∀ β, IsTangentialP (hb β))
    (hlip : ∀ β, IsLipDiffP (hb β) (Lh β))
    (hGh : ∀ β, ∀ y ∈ mixedProfiles (fun i : {i // blk i = some β} => A i.1),
      pl2 (pgrad (hb β) y) ≤ Gh β)
    (hG : ∀ i, ∀ x ∈ mixedProfiles A, l2 (utilGrad u i x) ≤ G i)
    (hLyap : ∀ x ∈ mixedProfiles A,
      q x ≤ γ + rate u (fun z => ∑ β, hb β (fun i => z i.1)) x)
    (T : ℕ) (hT : 1 ≤ T) (η : I → ℕ → ℝ) (x : ℕ → Profile A)
    (hrun : IsOGARun u blk η T x),
    (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, q (x t) ≤
      γ + ∑ β, (1 / (T : ℝ)) * (1 / η β T + ∑ t ∈ Icc 1 T, η β t) *
        (2 * ((univ.filter (fun i => blk i = some β)).card : ℝ) * Gh β +
          2 * Lh β * (∑ i ∈ univ.filter (fun i => blk i = some β), G i) ^ 2)) : False :=
  solution @H
