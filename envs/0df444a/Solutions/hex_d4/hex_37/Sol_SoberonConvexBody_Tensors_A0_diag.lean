-- Prove2me | solution 1 for SoberonConvexBody.Tensors.A0_diag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:03:19.329697+00:00
-- url     : https://prove2.me/submissions/930c28e4-0a40-48e7-b2a7-2771055301ae

import Mathlib
import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Tensors
open scoped BigOperators
local notation "x₀(" x ")" => x (0 : Fin 4)
local notation "x₁(" x ")" => x (1 : Fin 4)
local notation "x₂(" x ")" => x (2 : Fin 4)
local notation "x₃(" x ")" => x (3 : Fin 4)
namespace SoberonConvexBody.Tensors
theorem _root_.solution (x : E4) :
    A0 x x x = x₀(x) * mForm x x := by
  simp [A0]
  ring
end SoberonConvexBody.Tensors
