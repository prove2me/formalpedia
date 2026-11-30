-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.gramR_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:29:31.303093+00:00
-- url     : https://prove2.me/submissions/1aec25f0-a381-4581-9068-5c5c66c50c35

import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
import Definitions.hex_bc.hex_f3.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC
import Theorems.hex_88.hex_1d.Thm_ReciprocityTheory_GeometryOfNumbersTheory_gram_posDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
private lemma finsupp_sum_sum_star_mul_eq_qR {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (y : Fin r →₀ ℝ) :
    (y.sum fun i xi => y.sum fun j xj => star xi * M i j * xj) = qR M y := by
  unfold qR
  rw [Finsupp.sum_fintype]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype]
    · simp only [star_trivial]
    · intro j
      simp
  · intro i
    simp
private lemma finsupp_sum_sum_star_mul_re_eq_qC {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) (z : Fin r →₀ ℂ) :
    (z.sum fun i xi => z.sum fun j xj => star xi * G i j * xj).re = qC G z := by
  unfold qC
  rw [Finsupp.sum_fintype]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype]
    · simp only [Complex.star_def]
    · intro j
      simp
  · intro i
    simp
private lemma qR_map_re_eq_qC_ofReal {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) (y : Fin r → ℝ) :
    qR (G.map Complex.re) y = qC G (fun i => (y i : ℂ)) := by
  unfold qR qC
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.re_ofReal_mul, Complex.re_mul_ofReal, Matrix.map_apply] <;> ring
end ReciprocityTheory.GeometryOfNumbersTheory
namespace ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
end ReciprocityTheory.GeometryOfNumbersTheory
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution (h : HermFam K V) {r : ℕ} {v : Fin r → V} (hli : LinearIndependent K v)
    (w : {w : InfinitePlace K // w.IsReal}) : (gramR h v w).PosDef := by
  have hG := gram_posDef h w.1.embedding hli
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun y hy => ?_⟩
  · simp only [gramR, Matrix.map_apply, star_trivial]
    rw [← hG.1.apply i j]
    simp [Complex.star_def]
  · have hz : Finsupp.mapRange (fun a : ℝ => (a : ℂ)) Complex.ofReal_zero y ≠ 0 := by
      intro h0
      apply hy
      ext i
      simpa using DFunLike.congr_fun h0 i
    have h1 := (Complex.lt_def.mp (hG.2 hz)).1
    rw [finsupp_sum_sum_star_mul_re_eq_qC] at h1
    have h2 : (⇑(Finsupp.mapRange (fun a : ℝ => (a : ℂ)) Complex.ofReal_zero y)) =
        fun i => (y i : ℂ) := by
      funext i
      simp
    rw [h2, ← qR_map_re_eq_qC_ofReal] at h1
    rw [finsupp_sum_sum_star_mul_eq_qR]
    simpa [gramR] using h1
end ReciprocityTheory.GeometryOfNumbersTheory
