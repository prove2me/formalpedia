-- Prove2me | solution 1 for Komlos.overlap_eq_one_sub_tvDist
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:56:28.005608+00:00
-- url     : https://prove2.me/submissions/b29cb721-a37a-43f2-926a-8b8f4bc955f6

module
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Theorems.hex_60.hex_d2.Thm_Komlos_tvDist_eq_sum
public import Theorems.hex_96.hex_77.Thm_Komlos_overlap_eq_sum
public import Theorems.hex_be.hex_b5.Thm_Komlos_mass_eq_sum


set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution {P Q : E →₀ ℝ} (hP : IsDist P) (hQ : IsDist Q) :
    overlap P Q = 1 - tvDist P Q := by
  classical
  have hmin (x) : min (P x) (Q x) = 2⁻¹ * (P x + Q x - |P x - Q x|) := by
    grind
  rw [overlap_eq_sum subset_union_left subset_union_right,
    tvDist_eq_sum subset_union_left subset_union_right, sum_congr rfl (by intro x _; exact hmin x),
    ← Finset.mul_sum, sum_sub_distrib, sum_add_distrib, ← mass_eq_sum subset_union_left,
    ← mass_eq_sum subset_union_right, hP.mass_eq, hQ.mass_eq]
  ring
end Komlos
