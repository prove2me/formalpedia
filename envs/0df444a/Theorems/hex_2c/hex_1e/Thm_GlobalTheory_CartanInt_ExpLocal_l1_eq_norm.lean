-- Prove2me | Theorems.hex_2c.hex_1e.Thm_GlobalTheory_CartanInt_ExpLocal_l1_eq_norm
-- name    : GlobalTheory.CartanInt.ExpLocal.l1_eq_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:31:17.282941+00:00
-- url     : https://prove2.me/theorems/2c1e6c28-559c-5ac4-b373-88dfd4733f86
-- title:
--   Exp Local: l1 eq norm
-- statement:
--   The Exp Local construction uses the l1 eq norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExpLogNearOne.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExpLogNearOne.lean#L12-L13

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_ac.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpLogNearOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
open Filter Topology
open GlobalTheory GlobalTheory.CartanInt GlobalTheory.CartanInt.ExpLocal
attribute [local instance] GlobalTheory.CompactDualExists.sumNormedAddCommGroup
  GlobalTheory.CompactDualExists.sumNormedSpace

theorem GlobalTheory.CartanInt.ExpLocal.l1_eq_norm {n : Type} [Fintype n] (A : Matrix n n ℂ) : l1 A = ‖A‖ := by sorry
