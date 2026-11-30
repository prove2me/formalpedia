-- Prove2me | Theorems.hex_29.hex_d6.Thm_GlobalTheory_BadCount_IdemCen_fac_self
-- name    : GlobalTheory.BadCount.IdemCen.fac_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:44:14.998369+00:00
-- url     : https://prove2.me/theorems/29d69296-ae7c-521a-b7f4-4a86220a6e85
-- title:
--   Idem Cen: fac self
-- statement:
--   The Idem Cen construction uses the fac self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BadEltIdemCentral.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BadEltIdemCentral.lean#L21-L22

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_5d.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeD
import Definitions.hex_58.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadEltIdemCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
open GlobalTheory GlobalTheory.BadCount GlobalTheory.BadCount.IdemCen
variable (D : D7)
attribute [local instance] GlobalTheory.BadCount.IdemCen.neZeroTypePrime
variable {D}

theorem GlobalTheory.BadCount.IdemCen.fac_self (k : Fin 2) (t : Tup D k) (v : D.nd.PlG k) : fac D k t ⟨k, v⟩ = D.ntypes.eSer k (t v) := by sorry
