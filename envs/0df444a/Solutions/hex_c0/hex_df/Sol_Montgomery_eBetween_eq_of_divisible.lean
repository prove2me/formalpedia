-- Prove2me | solution 1 for Montgomery.eBetween_eq_of_divisible
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:44:00.800737+00:00
-- url     : https://prove2.me/submissions/9d5cf6e1-22e0-4ee2-aa8d-535a0ea5a7f9

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hdiv : Divisible G part) {i j l : Fin r} (hj : j ≠ i)
    (hl : l ≠ i) : eBetween G part i j = eBetween G part i l := by
  unfold eBetween
  refine sum_congr rfl fun v hv => ?_
  have h : part v = i := by simpa [P] using hv
  exact hdiv v j l (by rw [h]; exact hj) (by rw [h]; exact hl)
end Montgomery
