-- Prove2me | Theorems.hex_35.hex_94.Thm_OAI_NumberTheory_Beal_Cyclic_Brocard_prime_cost
-- name    : OAI.NumberTheory.Beal.Cyclic.Brocard.prime_cost
-- status  : Proved
-- author  : @Tariolle
-- created : 2026-12-17T00:56:29.797796+00:00
-- url     : https://prove2.me/theorems/35947cba-f77c-5df0-942f-d36ce32c599a
-- title:
--   Primes dividing $AJ$ when $n!=4AJ$
-- statement:
--   Let $n\ge15$, let $(A,J,1)$ be a primitive sum with $n!=4AJ$, and let $p$ be a prime. Put $k=v_p(A)+v_p(J)$. Then
--
--   1. if $k>0$, then $p$ divides the primorial $n\#$;
--   2. if $k=1$, then $p$ divides $\binom{n}{\lfloor n/2\rfloor}(n+1)$.
--
--   It bounds the primes that contribute negatively to the cyclic height sum by the primorial and by a central binomial coefficient, whose logarithms are $O(n)$.
-- source:
--   F. Tariolle, A Lean Proof of the Brocard–Ramanujan Conjecture, https://arxiv.org/abs/2612.26449, Section 3 (proof of Lemma 4). Lean: https://github.com/Tariolle/brocard-ramanujan/blob/8b32ea8c3760efc3223aad0cb3e71935fa5222fc/lean/PrimeBook.lean#L43-L76

import Definitions.hex_a2.hex_5e.Def_OAI_NumberTheory_Beal_Cyclic_Cover
import Definitions.hex_f2.hex_8a.Def_OAI_NumberTheory_Beal_Jets
import Definitions.hex_6a.hex_b5.Def_OAI_NumberTheory_Beal_Cyclic_Global
import Definitions.hex_8f.hex_3f.Def_OAI_NumberTheory_Beal_Cyclic_Local
import Definitions.hex_5e.hex_76.Def_OAI_NumberTheory_Beal_PrimitiveSum
import Definitions.hex_0a.hex_d1.Def_OAI_NumberTheory_Beal_Numerics_Raw
import Definitions.hex_6c.hex_8a.Def_OAI_NumberTheory_Beal_Numerics_Interval
import Definitions.hex_e4.hex_2b.Def_OAI_NumberTheory_Beal_Numerics_Exp
import Definitions.hex_06.hex_a2.Def_OAI_NumberTheory_Beal_Cyclic_Brocard_Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open OAI OAI.NumberTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Cyclic.Brocard Real
variable {n A J : ℕ}

theorem OAI.NumberTheory.Beal.Cyclic.Brocard.prime_cost (hn : 15 ≤ n) (h : PrimitiveSum A J 1)
    (hf : n.factorial = 4 * (A * J)) (p : Nat.Primes) :
    let k := A.factorization p.val + J.factorization p.val
    (0 < k → 1 ≤ (primorial n).factorization p.val) ∧
    (k = 1 → 1 ≤ (n.choose (n/2) * (n+1)).factorization p.val) := by sorry
