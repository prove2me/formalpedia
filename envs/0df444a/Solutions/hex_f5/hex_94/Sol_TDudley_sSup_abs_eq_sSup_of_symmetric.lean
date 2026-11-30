-- Prove2me | solution 1 for TDudley.sSup_abs_eq_sSup_of_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:07:07.391855+00:00
-- url     : https://prove2.me/submissions/fe5d0142-c881-4ea1-bf8e-d473d1db373f

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley

set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {S : Set ℝ} (hS_nonempty : S.Nonempty) (hS_bdd : BddAbove S)
  (hS_symm : ∀ x ∈ S, -x ∈ S) :
  sSup (Set.image abs S) = sSup S := by
    rw [ @csSup_eq_of_forall_le_of_forall_lt_exists_gt ];
    · exact hS_nonempty.image _;
    · rintro _ ⟨ x, hx, rfl ⟩ ; cases abs_cases x <;> linarith [ le_csSup hS_bdd hx, le_csSup hS_bdd ( hS_symm x hx ) ] ;
    · intro w hw;
      rcases exists_lt_of_lt_csSup hS_nonempty hw with ⟨ x, hx₁, hx₂ ⟩;
      exact ⟨ |x|, Set.mem_image_of_mem _ hx₁, by cases abs_cases x <;> linarith ⟩
end TDudley
