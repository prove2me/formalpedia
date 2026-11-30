-- Prove2me | Theorems.hex_1c.hex_44.Thm_Nikodym_LowerBound_quotDim_sup_le_of_ne
-- name    : Nikodym.LowerBound.quotDim_sup_le_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:30:37.104133+00:00
-- url     : https://prove2.me/theorems/1c44c843-9218-48a1-ad12-ee1f4403bbd0
-- title:
--   Lower Bound: quot Dim sup le of ne
-- statement:
--   Blueprint B02(iii): for distinct primes `Q ≠ Q'` of the same quotient dimension `k`,
--   `quotDim (Q ⊔ Q') ≤ k - 1` (with the junk value `quotDim ⊤ = 0` if `Q ⊔ Q' = ⊤`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean#L215-L223
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean#L215-L223

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}

theorem Nikodym.LowerBound.quotDim_sup_le_of_ne {Q Q' : Ideal (MvPolynomial (Fin N) K)} [Q.IsPrime] [Q'.IsPrime]
    {k : ℕ} (hQ : quotDim Q = k) (hQ' : quotDim Q' = k) (hne : Q ≠ Q') :
    quotDim (Q ⊔ Q') ≤ k - 1 := by sorry
