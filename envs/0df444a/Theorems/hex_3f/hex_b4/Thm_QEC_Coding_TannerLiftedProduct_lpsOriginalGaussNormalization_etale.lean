-- Prove2me | Theorems.hex_3f.hex_b4.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalGaussNormalization_etale
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalGaussNormalization_etale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T04:22:51.970797+00:00
-- url     : https://prove2.me/theorems/3fb483a3-9efd-47f6-a04a-e5a466315ac3
-- title:
--   Tanner Lifted Product: lps Original Gauss Normalization etale
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Gauss Normalization etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalGaussSpecialFiber.lean#L57-L72
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalGaussSpecialFiber.lean#L57-L72

import Definitions.hex_71.hex_70.Def_QEC_Coding_ExpanderCodes_LPSOriginalGaussLocalOrder
import Definitions.hex_fc.hex_0a.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerProperModel
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Ideal.Height
import Definitions.hex_c5.hex_1b.Def_QEC_Coding_ExpanderCodes_LPSOriginalGaussSpecialFiber
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
attribute [local instance] lpsOriginalGaussPrime_isPrime lpsOriginalGaussPrime_principal

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalGaussNormalization_etale
    (N : ℕ) [NeZero N] (hN : 0 < N) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    let := lpsOriginalJFractionEmbeddingQ.toAlgebra
    let := (lpsOriginalGaussAffineToGenerated N hN p).toAlgebra
    let : Algebra (LPSOriginalGaussBase p) (lpsOriginalGeneratedFunctionFieldQ N hN) :=
      ((lpsOriginalGaussAffineToGenerated N hN p).comp
        (algebraMap (LPSOriginalGaussBase p) (LPSOriginalGaussAffineOrder N hN p))).toAlgebra
    Algebra.Etale (LPSOriginalGaussBase p)
      (integralClosure (LPSOriginalGaussBase p) (lpsOriginalGeneratedFunctionFieldQ N hN)) := by sorry
