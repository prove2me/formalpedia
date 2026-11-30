-- Prove2me | solution 1 for Komlos.tvDist_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:54:12.913951+00:00
-- url     : https://prove2.me/submissions/6a8f35ac-4737-4e05-9b08-9ccc0fcba21f

module
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution (P Q : E →₀ ℝ) : 0 ≤ tvDist P Q := by
  rw [tvDist]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg ?_)
  intros
  exact abs_nonneg _
end Komlos
