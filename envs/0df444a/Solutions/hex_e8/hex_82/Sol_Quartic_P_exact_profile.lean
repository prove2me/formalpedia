-- Prove2me | solution 1 for Quartic.P_exact_profile
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-13T19:16:32.602453+00:00
-- url     : https://prove2.me/submissions/78fbf8e6-93f5-406d-b406-a50cd6900dc8

import Definitions.hex_20.hex_04.Def_QQuarticPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option maxRecDepth 16000
set_option autoImplicit false
open Quartic

theorem solution :
    v45Rows.length = 229 ∧
    P.totalDegree = 4 ∧
    P.support.card = 3679 ∧
    Quartic.coeff (exponent [input, input, input, input]) P = 1 ∧
    (∀ z : Int, (∀ d, z ∣ Quartic.coeff d P) → z = 1 ∨ z = -1) ∧
    (∀ d, |Quartic.coeff d P| ≤ (149 : Int) ^ 19366) ∧
    (∃ d, |Quartic.coeff d P| = (149 : Int) ^ 19366) := by
  exact ⟨v45Rows_count, P_totalDegree, P_support_card, P_unit_coefficient,
    P_content_one, P_coeff_le, P_coeff_attained⟩

