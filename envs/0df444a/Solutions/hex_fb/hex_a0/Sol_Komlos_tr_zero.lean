-- Prove2me | solution 1 for Komlos.tr_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:37:54.681223+00:00
-- url     : https://prove2.me/submissions/9778bd88-c801-4073-9b3b-ad3301bdb30a

module
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*} [AddCommGroup E]
namespace Komlos
theorem _root_.solution (P : E →₀ ℝ) : tr 0 P = P := by
  ext x
  simp
end Komlos
