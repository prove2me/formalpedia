-- Prove2me | solution 1 for SumsDifferences.pushEntropy_eq_log_card_of_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:26.054513+00:00
-- url     : https://prove2.me/submissions/fcd8a00f-c9d1-4590-ac43-6d34e7aa89ee

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Theorems.hex_fe.hex_cf.Thm_SumsDifferences_entropy_uniform

set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α : Type*}
namespace SumsDifferences
theorem _root_.solution [DecidableEq α] {s : Finset ι} {p : ι → ℝ}
    {f : ι → α} {t : Finset α} (himg : s.image f = t)
    (hunif : ∀ a ∈ t, pushWeight s p f a = (#t : ℝ)⁻¹) :
    pushEntropy s p f = Real.log #t := by
  rw [pushEntropy, himg]
  rw [show entropy t (pushWeight s p f) = entropy t (fun _ => (#t : ℝ)⁻¹) from
    Finset.sum_congr rfl fun a ha => by rw [hunif a ha]]
  exact entropy_uniform t
end SumsDifferences
