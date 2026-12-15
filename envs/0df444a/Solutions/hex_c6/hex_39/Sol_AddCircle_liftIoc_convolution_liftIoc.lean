-- Prove2me | solution 1 for AddCircle.liftIoc_convolution_liftIoc
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:39:06.525274+00:00
-- url     : https://prove2.me/submissions/83b387bf-da39-4e92-8cf6-277e31c9b0e7


import Definitions.hex_bd.hex_83.Def_Young_Carleson_MeasureTheory_Integral_Periodic
import Theorems.hex_b4.hex_d9.Thm_AddCircle_liftIco_coe_apply_of_periodic
import Theorems.hex_2a.hex_a1.Thm_AddCircle_liftIco_eq_liftIoc
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique

section

-- Upstreaming status: looks nice and clean
-- First lemmas augment mathlib ones (or replace some proofs),
-- remaining ones are new (and can perhaps be a new file indeed).

open Set Function MeasureTheory MeasureTheory.Measure TopologicalSpace AddSubgroup intervalIntegral

open scoped MeasureTheory NNReal ENNReal

open scoped Convolution

section AE

variable (T : ℝ) [hT : Fact (0 < T)]



variable {B : Type*} {T a : ℝ} [hT : Fact (0 < T)] (f : ℝ → B)



end AE

namespace AddCircle

variable (T : ℝ) [hT : Fact (0 < T)]

-- Add before `measurableEquivIoc`




-- Replacement for existing proof of `measurableEquivIoc` now that the proof of `measurable_toFun`
-- is extracted as a separate lemma. The name is primed here only to avoid a collision.


-- Replacement for existing proof of `measurableEquivIco` now that the proof of `measurable_toFun`
-- is extracted as a separate lemma. The name is primed here only to avoid a collision.


variable {E : Type*} (T a : ℝ) [hT : Fact (0 < T)] {f : ℝ → E}



end AddCircle


namespace MeasureTheory

open AddCircle

variable {E : Type*} (T a : ℝ) [hT : Fact (0 < T)] {f : ℝ → E}













end MeasureTheory


namespace AddCircle

section Convolution

variable {𝕜 E E' F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F]
  [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 E'] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F] (L : E →L[𝕜] E' →L[𝕜] F) {f : ℝ → E} {g : ℝ → E'}

variable {T : ℝ} [hT : Fact (0 < T)] (a : ℝ)

theorem liftIco_convolution_liftIco (hf : f.Periodic T) (hg : g.Periodic T) :
    liftIco T a f ⋆[L] liftIco T a g = liftIco T a fun x ↦ ∫ y in a..a+T, L (f y) (g (x - y)) := by
  refine funext (fun q ↦ QuotientAddGroup.induction_on q (fun x ↦ ?_))
  have : Periodic (fun x ↦ ∫ y in a..a+T, L (f y) (g (x-y))) T := by
    intro; refine integral_congr (fun _ _ ↦ ?_); rw [add_sub_right_comm, hg]
  rw [convolution, ← AddCircle.intervalIntegral_preimage T a, liftIco_coe_apply_of_periodic a this]
  refine integral_congr (fun y _ ↦ ?_)
  rw [AddCircle.liftIco_coe_apply_of_periodic a hf, ← AddCircle.liftIco_coe_apply_of_periodic a hg]
  rfl



end Convolution

section eLpNorm

variable {𝕜 B : Type*} [NormedAddCommGroup B]

variable (T : ℝ) [hT : Fact (0 < T)] (a a' : ℝ) {f : ℝ → B} (hf : AEStronglyMeasurable f)
include hf

















end eLpNorm

end AddCircle

end

open Set Function MeasureTheory MeasureTheory.Measure TopologicalSpace AddSubgroup intervalIntegral
open scoped MeasureTheory NNReal ENNReal
open scoped Convolution
open AddCircle
variable {𝕜 E E' F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F]
  [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 E'] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F] (L : E →L[𝕜] E' →L[𝕜] F) {f : ℝ → E} {g : ℝ → E'}
variable {T : ℝ} [hT : Fact (0 < T)] (a : ℝ)

theorem solution (hf : f.Periodic T) (hg : g.Periodic T) :
    liftIoc T a f ⋆[L] liftIoc T a g = liftIoc T a fun x ↦ ∫ y in a..a+T, L (f y) (g (x - y)) := by
  have : Periodic (fun x ↦ ∫ y in a..a+T, L (f y) (g (x-y))) T := by
    intro; refine integral_congr (fun _ _ ↦ ?_); rw [add_sub_right_comm, hg]
  rw [← liftIco_eq_liftIoc a a hf, ← liftIco_eq_liftIoc a a hg, ← liftIco_eq_liftIoc a a this]
  exact liftIco_convolution_liftIco L a hf hg
