-- Prove2me | Theorems.hex_36.hex_cc.Thm_OAI_ShortEgyptian_frequency_bad_sum
-- name    : OAI.ShortEgyptian.frequency_bad_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T00:12:16.105211+00:00
-- url     : https://prove2.me/theorems/36cca5e8-08ab-49a5-9034-3b4c3efcabda
-- title:
--   Counting bound: few elements have a Fourier coefficient above $\delta^3$ at some frequency $l\le\delta^{-4}$
-- statement:
--   Let $\Omega$ be a finite set, $F\colon\Omega\times\mathbb{N}\to\mathbb{C}$ any function, and $\delta>0$, $E\ge0$ real numbers; put $H=\lfloor\delta^{-4}\rfloor$. Suppose that for every integer $l$ with $1\le l\le H$
--
--   $$\sum_{\omega\in\Omega}|F(\omega,l)|^2\le E .$$
--
--   Then the number of $\omega\in\Omega$ having some frequency $l\in\{1,\dots,H\}$ with $|F(\omega,l)|>\delta^3$ is at most $E/\delta^{10}$:
--
--   $$
--   \#\bigl\{\omega\in\Omega:\ \exists\,l\in\{1,\dots,H\},\ |F(\omega,l)|>\delta^3\bigr\}\;\le\;\frac{E}{\delta^{10}} .
--   $$
--
--   This is the unnormalized (counting) form of the union–Markov bound. Summed second moments at each low frequency control how many elements of $\Omega$ are Fourier-bad. It is used with $\Omega$ a window of moduli $u$ and $F(u,l)$ a normalized exponential sum modulo $u$.
--
--   **Formalization Note** The left-hand side is the sum over $\omega$ of an `if … then (1:ℝ) else 0` indicator, i.e. the cardinality as a real number; $H$ is the natural-number floor `⌊1/δ^4⌋₊`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/ShortEgyptian/ListSelection.lean#L74-L90

import Mathlib
import Definitions.hex_3c.hex_31.Def_ShortEgyptianFractions
import Definitions.hex_b3.hex_24.Def_OAI_NumberTheory_ShortEgyptian_Basic
import Definitions.hex_b1.hex_00.Def_OAI_NumberTheory_ShortEgyptian_FirstDerivative
import Definitions.hex_7a.hex_6d.Def_OAI_NumberTheory_ShortEgyptian_ReciprocalDifferences
import Definitions.hex_c6.hex_de.Def_OAI_NumberTheory_ShortEgyptian_IntervalDifferencing
import Definitions.hex_1b.hex_36.Def_OAI_NumberTheory_ShortEgyptian_IteratedDifferencing
import Definitions.hex_e3.hex_5e.Def_OAI_NumberTheory_ShortEgyptian_ParameterBounds
import Definitions.hex_b6.hex_9c.Def_OAI_NumberTheory_ShortEgyptian_FourierDiscrepancy
import Definitions.hex_f4.hex_b3.Def_OAI_NumberTheory_ShortEgyptian_WindowSpectrum
import Definitions.hex_12.hex_12.Def_OAI_NumberTheory_ShortEgyptian_WindowDiscrepancy
import Definitions.hex_f8.hex_ae.Def_OAI_NumberTheory_ShortEgyptian_EmpiricalDiscrepancy
import Definitions.hex_ae.hex_7f.Def_OAI_NumberTheory_ShortEgyptian_DivisorWeights
import Definitions.hex_e4.hex_7d.Def_OAI_NumberTheory_ShortEgyptian_TruncatedDivisors
import Definitions.hex_3b.hex_df.Def_OAI_NumberTheory_ShortEgyptian_SmoothBounds
import Definitions.hex_92.hex_35.Def_OAI_NumberTheory_ShortEgyptian_DivisorMoments
import Definitions.hex_11.hex_2f.Def_OAI_NumberTheory_ShortEgyptian_PrimeLists
import Definitions.hex_79.hex_d3.Def_OAI_NumberTheory_ShortEgyptian_PrimeProducts
import Definitions.hex_f0.hex_c1.Def_OAI_NumberTheory_ShortEgyptian_HammingDistance
import Definitions.hex_e4.hex_f7.Def_OAI_NumberTheory_ShortEgyptian_SamplePartitions
import Definitions.hex_9d.hex_a4.Def_OAI_NumberTheory_ShortEgyptian_ProductCorrelations
import Definitions.hex_9e.hex_c1.Def_OAI_NumberTheory_ShortEgyptian_ListSelection

open OAI OAI.ShortEgyptian
universe uI uΩ uJ uA uE uD uU
open scoped BigOperators
open Finset Classical

theorem OAI.ShortEgyptian.frequency_bad_sum {Ω : Type uΩ} [Fintype Ω]
    (F : Ω → ℕ → ℂ) (δ E : ℝ) (hδ : 0 < δ) (hE : 0 ≤ E)
    (hmoment : ∀ l ∈ Icc 1 ⌊1/δ^4⌋₊, (∑ ω, ‖F ω l‖^2) ≤ E) :
    (∑ ω, if ∃ l ∈ Icc 1 ⌊1/δ^4⌋₊, δ^3 < ‖F ω l‖ then (1:ℝ) else 0) ≤ E/δ^10 := by sorry
