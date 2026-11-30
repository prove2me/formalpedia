-- Prove2me | Theorems.hex_1e.hex_cc.Thm_OAI_CirculantHadamard_RamifiedLocal_exists_scalar_add_uniformizer_mul
-- name    : OAI.CirculantHadamard.RamifiedLocal.exists_scalar_add_uniformizer_mul
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T09:23:41.377983+00:00
-- url     : https://prove2.me/theorems/1ecc8cf1-772d-4719-bb06-ff6802072c8b
-- title:
--   Every element is a scalar plus a multiple of zeta minus one
-- statement:
--   Let $A$ be a commutative ring, $p,k\in\mathbb N$, and $E=A[X]/(\Phi_{p^{k+1}}(X))$ with root $\zeta$ and $\pi=\zeta-1$. Every $x\in E$ can be written as
--   $$
--   x=a+\pi\,b\qquad(a\in A,\ b\in E).
--   $$
--
--   Modulo $\pi$, every element of the ramified extension is congruent to a scalar from the base.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/LinearAlgebra/CirculantHadamard/RamifiedLocal.lean#L42-L63

import Mathlib
import Definitions.hex_ba.hex_8a.Def_CirculantHadamard
import Definitions.hex_05.hex_b1.Def_OAI_LinearAlgebra_CirculantHadamard_Basic
import Definitions.hex_2b.hex_35.Def_OAI_LinearAlgebra_CirculantHadamard_Witnesses
import Definitions.hex_d4.hex_29.Def_OAI_LinearAlgebra_CirculantHadamard_MatrixBridge
import Definitions.hex_ef.hex_0d.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicRing
import Definitions.hex_1d.hex_30.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicNorm
import Definitions.hex_c9.hex_96.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicProjection
import Definitions.hex_bd.hex_87.Def_OAI_LinearAlgebra_CirculantHadamard_LocalDVR
import Definitions.hex_9a.hex_08.Def_OAI_LinearAlgebra_CirculantHadamard_IntegerTwoLocal
import Definitions.hex_41.hex_e2.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicEvaluation
import Definitions.hex_62.hex_51.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicPolynomial
import Definitions.hex_8b.hex_3c.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedConjugation
import Definitions.hex_16.hex_50.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicIntegerEvaluation
import Definitions.hex_50.hex_53.Def_OAI_LinearAlgebra_CirculantHadamard_DyadicRemainder
import Definitions.hex_b8.hex_11.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedEisenstein
import Definitions.hex_9c.hex_b3.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedLocal

open OAI OAI.CirculantHadamard OAI.CirculantHadamard.RamifiedLocal
universe uA
open Polynomial

theorem OAI.CirculantHadamard.RamifiedLocal.exists_scalar_add_uniformizer_mul (A : Type uA) [CommRing A] (p k : ℕ)
    (x : Extension A p k) :
    ∃ a : A, ∃ b : Extension A p k,
      x = algebraMap A (Extension A p k) a + uniformizer A p k * b := by sorry
