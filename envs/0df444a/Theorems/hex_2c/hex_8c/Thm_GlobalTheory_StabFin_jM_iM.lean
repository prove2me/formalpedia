-- Prove2me | Theorems.hex_2c.hex_8c.Thm_GlobalTheory_StabFin_jM_iM
-- name    : GlobalTheory.StabFin.jM_iM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:51:45.067244+00:00
-- url     : https://prove2.me/theorems/2c8c88f1-9ecf-56ef-bcec-2d73a3c1e5ba
-- title:
--   Stab Fin: j M i M
-- statement:
--   The Stab Fin construction uses the j M i M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowMemConj.lean#L129-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowMemConj.lean#L129-L129

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount Polynomial
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.StabFin
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}

theorem GlobalTheory.StabFin.jM_iM (P : Pair G) (a : FM P) : jM P (iM P a) = iC P (jM P a) := by sorry
