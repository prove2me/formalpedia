-- Prove2me | solution 1 for PrettyGoodCriterion.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:24:56.471973+00:00
-- url     : https://prove2.me/submissions/abc5e345-3350-4f1f-940c-18233da22acf

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_77.hex_eb.Def_PrettyGoodCriterion_pgmError
import Definitions.hex_96.hex_c3.Def_PrettyGoodCriterion_pushState
import Definitions.hex_9d.hex_06.Def_PrettyGoodCriterion_codePGM

open scoped ComplexOrder

open PrettyGoodCriterion

namespace PG8

variable {X Y ι : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype ι] [DecidableEq ι]

lemma push_weighted (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (σ : X → Matrix ι ι ℂ) (f : X → Y) (y : Y) :
    ((pushPrior p f y : ℝ) : ℂ) • pushState p σ f y =
      ∑ x ∈ Finset.univ.filter (fun x => f x = y), (p x : ℂ) • σ x := by
  unfold pushState
  by_cases h : pushPrior p f y = 0
  · have hz : ∀ x ∈ Finset.univ.filter (fun x => f x = y), p x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hp x)).mp h
    rw [h]
    simp only [Complex.ofReal_zero, inv_zero, zero_smul]
    symm
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [hz x hx]
    simp
  · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h), one_smul]

lemma avg_push (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (σ : X → Matrix ι ι ℂ) (f : X → Y) :
    HolevoCQ.avgState (pushState p σ f) (pushPrior p f) = HolevoCQ.avgState σ p := by
  unfold HolevoCQ.avgState
  simp only [push_weighted p hp σ f]
  exact Finset.sum_fiberwise _ f _

lemma part1 (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (σ : X → Matrix ι ι ℂ) (f : X → Y) (yh : Y) :
    pgm (pushPrior p f) (pushState p σ f) yh =
      ∑ xh ∈ Finset.univ.filter (fun xh => f xh = yh), pgm p σ xh := by
  unfold pgm
  rw [avg_push p hp σ f]
  set S := invSqrt (HolevoCQ.avgState σ p)
  rw [show ((pushPrior p f yh : ℝ) : ℂ) • (S * pushState p σ f yh * S) =
      S * (((pushPrior p f yh : ℝ) : ℂ) • pushState p σ f yh) * S by
    rw [Matrix.mul_smul, Matrix.smul_mul]]
  rw [push_weighted p hp σ f yh, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma part2 (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (σ : X → Matrix ι ι ℂ) (f : X → Y) (y yh : Y) :
    ∑ x ∈ Finset.univ.filter (fun x => f x = y),
        ∑ xh ∈ Finset.univ.filter (fun xh => f xh = yh), p x * (σ x * pgm p σ xh).trace.re =
      pushPrior p f y *
        (pushState p σ f y * pgm (pushPrior p f) (pushState p σ f) yh).trace.re := by
  have h1 : pushPrior p f y *
      (pushState p σ f y * pgm (pushPrior p f) (pushState p σ f) yh).trace.re =
      ((((pushPrior p f y : ℝ) : ℂ) • pushState p σ f y) *
        pgm (pushPrior p f) (pushState p σ f) yh).trace.re := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [h1, push_weighted p hp σ f y, part1 p hp σ f yh, Finset.sum_mul]
  simp only [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun xh _ => ?_))
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma part3 (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (σ : X → Matrix ι ι ℂ) (f : X → Y) :
    ∑ x, ∑ xh ∈ Finset.univ.filter (fun xh => f xh ≠ f x), p x * (σ x * pgm p σ xh).trace.re =
      pgmError (pushPrior p f) (pushState p σ f) := by
  unfold pgmError
  simp only [← part2 p hp σ f]
  -- regroup the left side by `y = f x`
  set g : X → X → ℝ := fun x xh => p x * (σ x * pgm p σ xh).trace.re with hg
  rw [← Finset.sum_fiberwise Finset.univ f
    (fun x => ∑ xh ∈ Finset.univ.filter (fun xh => f xh ≠ f x), g x xh)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_comm]
  have hx : ∀ x ∈ Finset.univ.filter (fun x => f x = y),
      ∑ xh ∈ Finset.univ.filter (fun xh => f xh ≠ f x), g x xh =
      ∑ yh ∈ Finset.univ.erase y, ∑ xh ∈ Finset.univ.filter (fun xh => f xh = yh), g x xh := by
    intro x hx
    have hfx : f x = y := (Finset.mem_filter.mp hx).2
    rw [hfx]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun xh => f xh ≠ y))
      (t := Finset.univ.erase y) (g := f)
      (fun xh hxh => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hxh).2, Finset.mem_univ _⟩)]
    refine Finset.sum_congr rfl (fun yh hyh => ?_)
    have hne : yh ≠ y := (Finset.mem_erase.mp hyh).1
    congr 1
    ext xh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [h]; exact hne, h⟩
  rw [Finset.sum_congr rfl hx, Finset.sum_comm]

end PG8

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Fin 2 → Matrix ι ι ℂ)
    (hσ : ∀ b, QAlgorithms.IsDensityMatrix (σ b)) {n : ℕ} (C : Finset (Fin n → Fin 2)) (hC : 2 ≤ C.card)
    (i : Fin n) :
    (∀ bh : Fin 2,
        pgm (pushPrior (codePrior C) (fun c : C => c.1 i))
            (pushState (codePrior C) (codeStates σ C) (fun c : C => c.1 i)) bh =
          ∑ ch ∈ Finset.univ.filter (fun ch : C => ch.1 i = bh), codePGM σ C ch) ∧
    (∀ b bh : Fin 2,
        ∑ c ∈ Finset.univ.filter (fun c : C => c.1 i = b),
          ∑ ch ∈ Finset.univ.filter (fun ch : C => ch.1 i = bh),
            codePrior C c * (codeStates σ C c * codePGM σ C ch).trace.re =
          pushPrior (codePrior C) (fun c : C => c.1 i) b *
            (pushState (codePrior C) (codeStates σ C) (fun c : C => c.1 i) b *
              pgm (pushPrior (codePrior C) (fun c : C => c.1 i))
                (pushState (codePrior C) (codeStates σ C) (fun c : C => c.1 i)) bh).trace.re) ∧
    (∑ c : C, ∑ ch ∈ Finset.univ.filter (fun ch : C => ch.1 i ≠ c.1 i),
        codePrior C c * (codeStates σ C c * codePGM σ C ch).trace.re =
      pgmError (pushPrior (codePrior C) (fun c : C => c.1 i))
        (pushState (codePrior C) (codeStates σ C) (fun c : C => c.1 i))) := by
  refine ⟨PG8.part1 _ (fun _ => by unfold codePrior; positivity) _ _,
    PG8.part2 _ (fun _ => by unfold codePrior; positivity) _ _,
    PG8.part3 _ (fun _ => by unfold codePrior; positivity) _ _⟩
