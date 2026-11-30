-- Prove2me | Theorems.hex_16.hex_37.Thm_FairSelling_GeneralTPS_csafeU_of_full
-- name    : FairSelling.GeneralTPS.csafeU_of_full
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T01:31:13.963545+00:00
-- url     : https://prove2.me/theorems/16378746-5c31-423e-95bd-a2cb03e0da2c
-- title:
--   General TPS: csafe U of full
-- statement:
--   The General TPS construction uses the csafe U of full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/TPSSefxGeneral.lean#L266-L277
-- source:
--   https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/TPSSefxGeneral.lean#L266-L277

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_16.hex_c1.Def_RequestProject_LemmaEleven
import Definitions.hex_65.hex_44.Def_RequestProject_TPSApprox
import Definitions.hex_b4.hex_8e.Def_RequestProject_TPSCompute
import Definitions.hex_4b.hex_5c.Def_RequestProject_TPSSefx
import Definitions.hex_f6.hex_f1.Def_RequestProject_TPSSefxGeneral
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.GeneralTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}

theorem FairSelling.GeneralTPS.csafeU_of_full (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ) {s : Stage G n}
    (hs : s.Good v p eps) (hfull : s.served = Finset.univ) (i j : Fin n) :
    CSafeU v p eps s.bundle s.cash i j := by sorry
