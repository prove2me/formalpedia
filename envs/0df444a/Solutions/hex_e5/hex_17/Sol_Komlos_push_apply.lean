-- Prove2me | solution 1 for Komlos.push_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:52:31.356532+00:00
-- url     : https://prove2.me/submissions/83a2235b-a8bd-4244-aa37-3e88b325e825

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]
variable {e : E →+ F} {he : Function.Injective e}
namespace Komlos
theorem _root_.solution (P : E →₀ ℝ) (x : E) : push e he P (e x) = P x :=
  Finsupp.embDomain_apply_self _ _ _
end Komlos
