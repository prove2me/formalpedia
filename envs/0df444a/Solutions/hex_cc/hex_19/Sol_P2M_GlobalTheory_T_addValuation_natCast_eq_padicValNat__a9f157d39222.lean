-- Prove2me | solution 1 for P2M_GlobalTheory_T_addValuation_natCast_eq_padicValNat__a9f157d39222
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:01:01.455749+00:00
-- url     : https://prove2.me/submissions/850e5f39-f13d-4e12-b014-cf3475525bf4

import Mathlib
import Definitions.hex_d0.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddValuationNatCastEqPadicValNat
import Mathlib
import Definitions.hex_3b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddValuationNatCastEqPadicValNatStatement
import Theorems.hex_47.hex_b7.Thm_GlobalTheory_addValuation_natCast_eq_padicValNat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (p : ℕ), p.Prime → v (p : C) = 1 → ∀ n : ℕ, n ≠ 0 → v (n : C) = (((padicValNat p n : ℕ) : ℝ) : WithTop ℝ) := by
  first | exact @GlobalTheory.addValuation_natCast_eq_padicValNat | exact GlobalTheory.addValuation_natCast_eq_padicValNat | (intros; apply GlobalTheory.addValuation_natCast_eq_padicValNat <;> assumption)
end _root_.GlobalTheory.T
