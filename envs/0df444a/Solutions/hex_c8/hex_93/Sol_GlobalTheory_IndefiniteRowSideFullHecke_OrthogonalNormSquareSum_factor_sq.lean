-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum.factor_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:29:54.120852+00:00
-- url     : https://prove2.me/submissions/fee18865-48fc-4c02-92b4-05e750955082

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_29.hex_9d.Def_Formalism_LocalRingCardinality_DataCoeff
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Theorems.hex_64.hex_4a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OrthogonalNormSquareSum_fockB_self_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum
variable {K : Type} [Field K] {N n : ℕ} (hN : N = n + 1) (G' : Matrix (Fin n) (Fin n) K) (g : K)
namespace GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum
theorem _root_.solution (lam : DomWeight N) (sg : DomWeight n) {T : ℝ} (hT : 0 < T) :
    factor hN lam sg T ^ 2 =
      T ^ (-Br.nBr lam sg) * (((Br.cBr hN lam sg : ℤ) : ℝ) ^ 2 * Br.kapBr ℝ hN lam sg) := by
  have hk : 0 ≤ Br.kapBr ℝ hN lam sg := div_nonneg (fockB_self_nonneg _) (fockB_self_nonneg _)
  have h1 : (T ^ (-((Br.nBr lam sg : ℤ) : ℝ) / 2)) ^ 2 = T ^ (-Br.nBr lam sg) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, ← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  rw [factor, mul_pow, mul_pow, h1, sq_abs, Real.sq_sqrt hk, mul_assoc]
end GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum
