-- Prove2me | Theorems.hex_0e.hex_9d.Thm_QEC_Distillation_HH18Parameterized_syndromeOutcome_accepted_iff
-- name    : QEC.Distillation.HH18Parameterized.syndromeOutcome_accepted_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T16:37:17.651853+00:00
-- url     : https://prove2.me/theorems/0e9d4cdc-445c-4d2d-af76-a99573d2d2b6
-- title:
--   HH18 Parameterized: syndrome Outcome accepted iff
-- statement:
--   The coarse accepted outcome is exactly the all-positive syndrome.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/Postselection.lean#L41-L44
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/Postselection.lean#L41-L44

import Definitions.hex_5d.hex_47.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_Syndrome
import Definitions.hex_c0.hex_13.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_Postselection
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.PauliSymplectic
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
universe u

theorem QEC.Distillation.HH18Parameterized.syndromeOutcome_accepted_iff (w r m : Nat) (syndrome : Syndrome w r m) :
    syndromeOutcome w r m syndrome = .accepted ↔
      syndrome = HH18PuncturedReedMuller.allPositiveSyndrome w r m := by sorry
