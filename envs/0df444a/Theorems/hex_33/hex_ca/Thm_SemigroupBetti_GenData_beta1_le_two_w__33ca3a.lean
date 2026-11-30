-- Prove2me | Theorems.hex_33.hex_ca.Thm_SemigroupBetti_GenData_beta1_le_two_w__33ca3a
-- name    : SemigroupBetti.GenData.beta1_le_two_w
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T03:06:20.445242+00:00
-- url     : https://prove2.me/theorems/33ca3a6b-bd7e-5e78-9631-864359d6506e
-- title:
--   Gen Data: beta1 le two w
-- statement:
--   `β₁ ≤ 2w`.
--
--   Source: https://github.com/BenKeene/semigroup-betti/blob/c94da4f5cb07e2ccf62c9ae18887aedd73e95bf2/SemigroupBetti/Main.lean#L33-L34
-- source:
--   https://github.com/BenKeene/semigroup-betti/blob/c94da4f5cb07e2ccf62c9ae18887aedd73e95bf2/SemigroupBetti/Main.lean#L33-L34

module
public import Definitions.hex_3e.hex_ac.Def_SemigroupBetti_Exceptional
public import Definitions.hex_37.hex_0f.Def_SemigroupBetti_Main
set_option autoImplicit false
@[expose] public section
public section
open SemigroupBetti
open SemigroupBetti.GenData
variable (G : GenData)

theorem SemigroupBetti.GenData.beta1_le_two_w : G.beta1 ≤ 2 * G.w := by sorry
