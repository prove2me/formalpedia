-- Prove2me | solution 1 for Komlos.mass_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:52:42.693741+00:00
-- url     : https://prove2.me/submissions/23ec3047-94ea-413e-947d-e036d0683452

module
public import Mathlib
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution (c : ℝ) (P : E →₀ ℝ) : mass (c • P) = c * mass P := by
  simp [mass, Finsupp.sum_smul_index', Finsupp.mul_sum]
end Komlos
