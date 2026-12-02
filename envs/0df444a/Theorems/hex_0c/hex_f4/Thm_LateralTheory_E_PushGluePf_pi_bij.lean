-- Prove2me | Theorems.hex_0c.hex_f4.Thm_LateralTheory_E_PushGluePf_pi_bij
-- name    : LateralTheory.E.PushGluePf.pi_bij
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:15:54.607469+00:00
-- url     : https://prove2.me/theorems/0cf4100a-630d-52e3-a63c-be4070c1bfa2
-- title:
--   Push Glue Pf: pi bij
-- statement:
--   The Push Glue Pf construction uses the pi bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushGluePf.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushGluePf.lean#L28-L38

import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
import Definitions.hex_c5.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_PushGluePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.KillCokPf.Asm
open scoped TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.PushGluePf

theorem LateralTheory.E.PushGluePf.pi_bij (hC : Coprod) (R : Type) [CommRing R] (F : Shv R) (n : ℤ) {ι : Type} [Finite ι]
    (Y : ι → CommRingCat.{0}) :
    Function.Bijective fun (x : H R (sch.obj (Spec (CommRingCat.of (∀ k, Y k)))) F n) (j : ι) => pS R F n (ev Y j) x := by sorry
