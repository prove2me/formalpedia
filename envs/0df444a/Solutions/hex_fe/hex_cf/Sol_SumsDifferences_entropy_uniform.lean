-- Prove2me | solution 1 for SumsDifferences.entropy_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:28:32.712256+00:00
-- url     : https://prove2.me/submissions/1a365fab-d992-425d-b962-711e34f2be74

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy

set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α : Type*}
namespace SumsDifferences
theorem _root_.solution (s : Finset ι) :
    entropy s (fun _ => (#s : ℝ)⁻¹) = Real.log #s := by
  rcases Finset.eq_empty_or_nonempty s with h | h
  · simp [entropy, h]
  · have hcard : (0 : ℝ) < #s := by exact_mod_cast h.card_pos
    simp only [entropy, Finset.sum_const, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
    field_simp
end SumsDifferences
