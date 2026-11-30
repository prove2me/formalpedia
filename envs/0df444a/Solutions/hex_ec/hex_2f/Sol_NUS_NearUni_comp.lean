-- Prove2me | solution 1 for NUS.NearUni.comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:15:33.996092+00:00
-- url     : https://prove2.me/submissions/280ca23d-5095-4c23-b7f9-3bb6fc937750

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
namespace NUS
namespace NearUni
theorem _root_.solution {κ κ' : Type*} {v : κ → ℤ} (hv : NearUni v) {f : κ' → κ}
    (hf : Function.Injective f) : NearUni (v ∘ f) :=
  ⟨fun c => hv.1 (f c), fun c c' h h' => hf (hv.2.1 (f c) (f c') h h'),
    fun c c' h h' => hf (hv.2.2 (f c) (f c') h h')⟩
end NearUni
end NUS
