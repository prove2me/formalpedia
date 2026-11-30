-- Prove2me | Theorems.hex_26.hex_0c.Thm_QEC_Coding_ProductExpansion_card_nonzeroRows_ge_distance
-- name    : QEC.Coding.ProductExpansion.card_nonzeroRows_ge_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T09:26:32.657195+00:00
-- url     : https://prove2.me/theorems/260ce9d1-1369-4361-a62b-5e67b0c1725f
-- title:
--   Product Expansion: card nonzero Rows ge distance
-- statement:
--   The first rank-lemma consequence of nonzero-block: a nonzero minimal
--   product codeword has at least `d` nonzero rows.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/ProductExpansion.lean#L1330-L1363
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/ProductExpansion.lean#L1330-L1363

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Definitions.hex_37.hex_62.Def_QEC_Coding_ExpanderCodes_ProductExpansion
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ProductExpansion
universe u v
variable {F : Type u} {W R R' : Type v}
variable [Field F] [Fintype F] [DecidableEq F]
variable [Fintype W] [Fintype R] [Fintype R']
omit [Fintype R] [Fintype R']

theorem QEC.Coding.ProductExpansion.card_nonzeroRows_ge_distance
    (h : Matrix R W F) (h' : Matrix R' W F) (d : Nat)
    (hPositive : 0 < d) (hLength : d ≤ Fintype.card W)
    (hDistance : ∀ c : Word F W, c ∈ (parityCheckCode h).carrier →
      c ≠ 0 → d ≤ HammingWeight c)
    (hDistance' : ∀ c : Word F W, c ∈ (parityCheckCode h').carrier →
      c ≠ 0 → d ≤ HammingWeight c)
    (x : Matrix W W F) (hx : ProductKernel h h' x)
    (hxNonzero : x ≠ 0)
    (hMinimal : IsDeltaMinimal h h' ((d : ℝ) / 3) x) :
    d ≤ (nonzeroRows x).card := by sorry
