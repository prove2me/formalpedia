-- Prove2me | Theorems.hex_17.hex_77.Thm_GlobalTheory_GoodTop_factorial_mul_coeff_charpolyRev_neg
-- name    : GlobalTheory.GoodTop.factorial_mul_coeff_charpolyRev_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T18:55:04.324261+00:00
-- url     : https://prove2.me/theorems/17770f73-9089-5fd3-b854-6d9394e410f4
-- title:
--   Good Top: factorial mul coeff charpoly Rev neg
-- statement:
--   The Good Top construction uses the factorial mul coeff charpoly Rev neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorialMulCoeffCharpolyRevNegEqSum.lean#L50-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorialMulCoeffCharpolyRevNegEqSum.lean#L50-L83

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_2e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorialMulCoeffCharpolyRevNegEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.factorial_mul_coeff_charpolyRev_neg {A : Type} [CommRing A] {r : Type} [Fintype r]
    [DecidableEq r] (M : Matrix r r A) (n : ℕ) :
    (n.factorial : A) * (Matrix.charpolyRev (-M)).coeff n =
      ∑ p : Fin n → r, ∑ π : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign π : ℤ) : A) * ∏ i, M (p i) (p (π i)) := by sorry
