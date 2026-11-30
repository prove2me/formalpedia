-- Prove2me | solution 1 for GlobalTheory.T.sandwich_datum_trace_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:57:48.872259+00:00
-- url     : https://prove2.me/submissions/31c89e60-e140-4507-b6f3-d9d2054ca182

import Mathlib
import Definitions.hex_ad.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumTraceEq
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_11.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumTraceEqStatement
import Theorems.hex_b0.hex_1e.Thm_GlobalTheory_trace_actH_eq_trace_actT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (GlobalTheory.Sandwich.root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (h : ℕ) (D : Datum ε h Λ) (a : Λ), (actH D a).trace = (actT D a).trace ∧ (actT D a).trace = padicToO p O (D.ρT a).trace := by
  first | exact @GlobalTheory.trace_actH_eq_trace_actT | exact GlobalTheory.trace_actH_eq_trace_actT | (intros; apply GlobalTheory.trace_actH_eq_trace_actT <;> assumption)
end _root_.GlobalTheory.T
