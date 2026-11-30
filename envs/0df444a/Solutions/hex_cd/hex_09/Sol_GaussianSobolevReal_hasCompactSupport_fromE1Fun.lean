-- Prove2me | solution 1 for GaussianSobolevReal.hasCompactSupport_fromE1Fun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:48:45.722522+00:00
-- url     : https://prove2.me/submissions/5ad1af72-55e1-495d-8aec-95f092bf7c8b

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution (g : GaussianSobolev.E 1 → ℝ) (hg : HasCompactSupport g) :
    HasCompactSupport (fromE1Fun g) := by
  unfold fromE1Fun
  -- HasCompactSupport is about tsupport, so use the equiv to transfer it
  have hcont : Continuous equivE1Real := linearIsometryEquivE1Real.continuous
  -- The coercions agree
  have heq_coe : ⇑equivE1Real = ⇑linearIsometryEquivE1Real.toHomeomorph := rfl
  -- Function.support (g ∘ e.symm) = e '' Function.support g
  have hsupp_eq : Function.support (g ∘ equivE1Real.symm) = equivE1Real '' Function.support g := by
    ext x
    simp only [Function.mem_support, ne_eq, Function.comp_apply, Set.mem_image]
    constructor
    · intro hx
      use equivE1Real.symm x
      exact ⟨hx, Equiv.apply_symm_apply _ _⟩
    · intro ⟨y, hy, hyx⟩
      rw [← hyx, Equiv.symm_apply_apply]
      exact hy
  -- closure (support (g ∘ e.symm)) = closure (e '' support g) = e '' closure (support g)
  -- since e is a homeomorphism
  rw [hasCompactSupport_def, hsupp_eq, heq_coe]
  rw [← linearIsometryEquivE1Real.toHomeomorph.image_closure (Function.support g)]
  exact hg.image hcont
end GaussianSobolevReal
