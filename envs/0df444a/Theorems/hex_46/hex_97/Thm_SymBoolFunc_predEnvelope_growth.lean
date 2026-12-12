-- Prove2me | Theorems.hex_46.hex_97.Thm_SymBoolFunc_predEnvelope_growth
-- name    : SymBoolFunc.predEnvelope_growth
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:51.904104+00:00
-- url     : https://prove2.me/theorems/46976d4e-49fd-517c-8a15-93ad23161a12
-- title:
--   Growth of the prediction envelope beyond distance $b_0$
-- statement:
--   For reals $V,a,h,\eta$ and an integer $b\ge0$, the prediction envelope is
--   $$G(b)=V\sqrt{a(b+1)}\,\exp\bigl(h+\eta b+2\sqrt{2hb}\bigr).$$
--   Let $V\ge0$, $a\ge0$, $h>0$, $\sigma>0$ and $\eta\le\sigma/32$, and let $b_0\ge0$ be an integer with $\sigma(b_0+1)\ge8$. Then for every integer $j\ge0$,
--   $$G(b_0+j)\;\le\;V\sqrt{a(b_0+1)}\,\exp\Bigl(h+\eta b_0+\frac{\sigma b_0}{16}+\frac{32h}{\sigma}\Bigr)\,e^{5\sigma j/32}.$$
--
--   In the proof of Proposition 6.6 (Separation) this shows that the $j$-dependent factors of the prediction bound grow at most like $e^{5\sigma j/32}$, which is summable against the weights $|\varkappa_j|e^{\sigma j/4}$ of $\Theta^{-1}$ from Lemma 6.5.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.4, proof of Proposition 6.6 (Separation); auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Separation.lean#L259-L313

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

theorem predEnvelope_growth {V a h η σ : ℝ} (hV : 0 ≤ V) (ha : 0 ≤ a) (hh : 0 < h)
    (hσ : 0 < σ) (hησ : η ≤ σ / 32) {b₀ : ℕ} (hb₀ : 8 ≤ σ * (b₀ + 1)) (j : ℕ) :
    predEnvelope V a h η (b₀ + j) ≤
      V * Real.sqrt (a * (b₀ + 1)) * Real.exp (h + η * b₀ + σ * b₀ / 16 + 32 * h / σ) *
        Real.exp (5 * σ * j / 32) := by sorry

end SymBoolFunc
