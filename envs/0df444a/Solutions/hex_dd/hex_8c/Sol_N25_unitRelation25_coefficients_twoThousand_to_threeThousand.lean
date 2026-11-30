-- Prove2me | solution 1 for N25.unitRelation25_coefficients_twoThousand_to_threeThousand
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:02:21.513301+00:00
-- url     : https://prove2.me/submissions/d7c8485a-464a-4d54-a3e8-8ccbf7a4fdaf

import Mathlib
import Theorems.hex_26.hex_84.Thm_N25_unitRelationNumeratorPolynomial25_coefficients
import Definitions.hex_a9.hex_6d.Def_N25_UnitRelationCertificate
import Definitions.hex_8b.hex_c4.Def_Polynomial_BinomialResidue
import Theorems.hex_42.hex_6b.Thm_N25_unitRelationClearedSeries25_coefficients_of_polynomial
import Definitions.hex_c8.hex_15.Def_N25_UnitRelation
import Definitions.hex_9f.hex_2a.Def_N25_UnitSeries

namespace N25

/-- The cleared coefficient certificate on the interval [2000, 3000). -/
theorem _root_.solution :
    ∀ n : Fin 1000, PowerSeries.coeff (2000 + n.val) unitRelationClearedSeries25 = 0 := by
  intro n
  exact unitRelationClearedSeries25_coefficients_of_polynomial 4951 199
    (by norm_num) unitRelationNumeratorPolynomial25_coefficients _ (by omega)

end N25
