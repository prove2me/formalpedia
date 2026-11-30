-- Prove2me | solution 1 for SYK.GaussianChaos.continuous_hermiteMulti
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:59:52.365579+00:00
-- url     : https://prove2.me/submissions/23023c5d-bf36-4e6c-991d-6c19d50ff1dc

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Theorems.hex_dd.hex_ee.Thm_SYK_GaussianChaos_contDiff_coordDeriv
public import Theorems.hex_98.hex_a9.Thm_SYK_GaussianChaos_hermiteList_multiIndexList
section
public section
open MeasureTheory ProbabilityTheory
namespace SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private theorem contDiff_hermiteList (l : List ι) :
    ContDiff ℝ ⊤ (hermiteList l) := by
  induction l with
  | nil => simpa [hermiteList] using
      (contDiff_const : ContDiff ℝ ⊤ (fun _ : ι → ℝ => (1 : ℝ)))
  | cons i l ih =>
      have hcoord : ContDiff ℝ ⊤ (fun g : ι → ℝ => g i) := by fun_prop
      change ContDiff ℝ ⊤
        (fun g => g i * hermiteList l g - coordDeriv i (hermiteList l) g)
      exact (hcoord.mul ih).sub (contDiff_coordDeriv i ih)
end SYK.GaussianChaos
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (α : ι → ℕ) : Continuous (hermiteMulti α) := by
  classical
  rw [← hermiteList_multiIndexList]
  exact (contDiff_hermiteList (multiIndexList α)).continuous
end SYK.GaussianChaos
