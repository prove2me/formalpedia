-- Prove2me | Theorems.hex_12.hex_4f.Thm_GlobalTheory_T_xi_mu_associated_of_primitive_roots
-- name    : GlobalTheory.T.xi_mu_associated_of_primitive_roots
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:01:07.341556+00:00
-- url     : https://prove2.me/theorems/124f5e8b-940f-533d-be7b-8cddea68ef80
-- title:
--   T: xi mu associated of primitive roots
-- statement:
--   The T construction uses the xi mu associated of primitive roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/XiMuAssociatedOfPrimitiveRootsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/XiMuAssociatedOfPrimitiveRootsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_75.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XiMuAssociatedOfPrimitiveRoots
import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_94.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XiMuAssociatedOfPrimitiveRootsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.xi_mu_associated_of_primitive_roots : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ ε' : PreTilt O p, IsPrimitiveRoot (root ε').untilt p → Associated (xi ε) (xi ε') ∧ Associated (mu ε) (mu ε') := by sorry
