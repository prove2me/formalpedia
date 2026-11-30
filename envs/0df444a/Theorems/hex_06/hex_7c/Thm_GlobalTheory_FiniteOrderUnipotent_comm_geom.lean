-- Prove2me | Theorems.hex_06.hex_7c.Thm_GlobalTheory_FiniteOrderUnipotent_comm_geom
-- name    : GlobalTheory.FiniteOrderUnipotent.comm_geom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:35:25.509656+00:00
-- url     : https://prove2.me/theorems/067c2485-8fce-4130-b8b6-57c203c1fa9c
-- title:
--   Finite Order Unipotent: comm geom
-- statement:
--   The Finite Order Unipotent construction uses the comm geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L49-L50

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]

theorem GlobalTheory.FiniteOrderUnipotent.comm_geom (B : AddMonoid.End A) (n : ℕ) : Commute (B - 1) (∑ i ∈ range n, B ^ i) := by sorry
