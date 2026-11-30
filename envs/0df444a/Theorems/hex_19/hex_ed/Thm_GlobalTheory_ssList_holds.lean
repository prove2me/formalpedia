-- Prove2me | Theorems.hex_19.hex_ed.Thm_GlobalTheory_ssList_holds
-- name    : GlobalTheory.ssList_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:08:09.002314+00:00
-- url     : https://prove2.me/theorems/19ed9a1f-281a-49ea-bd9e-7136cb3dd74b
-- title:
--   Global Theory: ss List holds
-- statement:
--   The Global Theory construction uses the ss List holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleConstituentsCharpolyProduct.lean#L171-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleConstituentsCharpolyProduct.lean#L171-L179

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleConstituentsCharpolyProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open Formalism.MainNotions.N Polynomial GlobalTheory.StringRepresentationDecomposition

theorem GlobalTheory.ssList_holds : SSList := by sorry
