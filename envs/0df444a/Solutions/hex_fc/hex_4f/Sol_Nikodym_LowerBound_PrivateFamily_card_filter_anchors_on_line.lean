-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.card_filter_anchors_on_line
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:29:32.839617+00:00
-- url     : https://prove2.me/submissions/be416a79-efcb-45c9-b9fe-29b98c64656e

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Theorems.hex_29.hex_e9.Thm_Nikodym_LowerBound_PrivateFamily_filter_anchors_on_line_eq

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution (e : E)
    [DecidablePred fun x : Fin d → F ↦ ∃ t : F, x = P.b e + t • P.v e] :
    #(P.anchors.filter fun x : Fin d → F ↦ ∃ t : F, x = P.b e + t • P.v e) = 1 := by
  rw [P.filter_anchors_on_line_eq e, card_singleton]
end Nikodym.LowerBound.PrivateFamily
