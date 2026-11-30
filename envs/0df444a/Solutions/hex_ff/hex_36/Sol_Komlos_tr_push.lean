-- Prove2me | solution 1 for Komlos.tr_push
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:35:13.63543+00:00
-- url     : https://prove2.me/submissions/60bc11d0-bb33-4bd8-b9f0-9ab545426fea

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
public import Theorems.hex_e5.hex_17.Thm_Komlos_push_apply
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.tr_zero


attribute [local simp] Komlos.push_apply

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]
variable {e : E →+ F} {he : Function.Injective e}
namespace Komlos
theorem _root_.solution (u : E) (P : E →₀ ℝ) : tr (e u) (push e he P) = push e he (tr u P) := by
  simp only [tr, push, equivMapDomain_eq_mapDomain, embDomain_eq_mapDomain, ← mapDomain_comp]
  congr 1
  ext x
  simp
end Komlos
