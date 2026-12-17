-- Prove2me | Theorems.hex_19.hex_cd.Thm_OAI_NumberTheory_Beal_Cyclic_Brocard_pair_bound
-- name    : OAI.NumberTheory.Beal.Cyclic.Brocard.pair_bound
-- status  : Proved
-- author  : @Tariolle
-- created : 2026-12-17T00:56:20.80548+00:00
-- url     : https://prove2.me/theorems/19cdb968-7b6e-51f4-b8fb-5b52ab452e2c
-- title:
--   Conditional height inequality for $n!=4AJ$
-- statement:
--   Assume the global cyclic height inequality for the cyclic local predicate. Let $n\ge15$ and let $(A,J,1)$ be a primitive sum with $n!=4AJ$. Then
--
--   $$0.464(\log A+\log J)\le2\Bigl(\max\bigl(\tfrac{\operatorname{logHt}(A,J,1)}3,10\bigr)+2.333\Bigr)+0.928\log(n\#)+0.536\log\Bigl(\tbinom{n}{\lfloor n/2\rfloor}(n+1)\Bigr)+1.392\log3.$$
--
--   Combined with the numerical endpoint inequality, which reverses this inequality for $n\ge10^6$, it bounds every solution of Brocard's equation.
-- source:
--   F. Tariolle, A Lean Proof of the Brocard–Ramanujan Conjecture, https://arxiv.org/abs/2612.26449, Section 3 (proof of Lemma 4). Lean: https://github.com/Tariolle/brocard-ramanujan/blob/8b32ea8c3760efc3223aad0cb3e71935fa5222fc/lean/PrimeBook.lean#L119-L141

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

theorem OAI.NumberTheory.Beal.Cyclic.Brocard.pair_bound (hg : Global Shape.Local)
    (hn : 15 ≤ n) (h : PrimitiveSum A J 1)
    (hf : n.factorial = 4 * (A * J)) :
    0.464 * (log A + log J) ≤
      2 * (max (logHt A J 1 / 3) 10 + 2.333) +
      0.928 * log (primorial n) +
      0.536 * log ((n.choose (n/2) * (n+1) : ℕ) : ℝ) + 1.392 * log 3 := by sorry
