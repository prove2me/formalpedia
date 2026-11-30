-- Prove2me | solution 1 for SYK.GaussianChaos.partialList_eq_partialMulti
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:05:46.383175+00:00
-- url     : https://prove2.me/submissions/294d1355-f99a-4646-a382-d152a15f7c7b

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Theorems.hex_a7.hex_d1.Thm_SYK_GaussianChaos_partialList_perm
public import Theorems.hex_50.hex_a8.Thm_SYK_GaussianChaos_multiIndexList_count

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (l : List ι)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ l.length f) :
    partialList l f = partialMulti (fun i => l.count i) f := by
  apply partialList_perm _ hf
  exact List.perm_iff_count.mpr fun i => (multiIndexList_count (fun j => l.count j) i).symm
end SYK.GaussianChaos
