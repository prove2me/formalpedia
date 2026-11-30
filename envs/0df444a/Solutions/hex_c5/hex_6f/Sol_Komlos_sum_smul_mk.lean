-- Prove2me | solution 1 for Komlos.sum_smul_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:57:08.232607+00:00
-- url     : https://prove2.me/submissions/d13dd81d-dc2f-4cd2-ba02-31f4cd968ce0

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution [AddCommGroup E] [Module ℝ E] (A : E →₀ ℝ) (c : ℝ) :
    (A.sum fun x r ↦ r • ((x, c) : E × ℝ)) = (mean A, mass A * c) := by
  rw [mean, mass, Finsupp.sum, Finsupp.sum, Finsupp.sum, Finset.sum_mul, Prod.ext_iff,
    Prod.fst_sum, Prod.snd_sum]
  refine ⟨?_, ?_⟩ <;> congr
end Komlos
