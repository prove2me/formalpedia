-- Prove2me | Theorems.hex_42.hex_2f.Thm_primeGaps168_six_zero_cells
-- name    : primeGaps168_six_zero_cells
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:14:35.392553+00:00
-- url     : https://prove2.me/theorems/422fd81d-d54d-5e2f-a10b-47581a013259
-- title:
--   Six vanishing integrals in the 37-dimensional prime gap sieve
-- statement:
--   Let $m=3$ and $a\in\{0.42045,0.42184,0.42326,0.42448,0.42665\}$, or let $m=4$ and $a=0.44062$. On a measure space $(X,\mu)$ let $f$ be real-valued and assign $2m$ real coordinates to each point. Wherever $f$ is nonzero, assume the coordinates sum to one, each is at least $1-2a$, and every subset sum lies outside $[a,1-a]$. Then $f$ vanishes identically and its integral is zero.
--
--   This is a sufficient condition for the six zero-price entries in the high integral table. It establishes no prime gap bound on its own.
-- source:
--   Derived lemma for Xinrui Li, PrimeGaps168. See https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/certificates/cells.tsv (k,j) = (6–10,4) and (15,6), https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168GateAuditLabelsPnt.lean#L43-L47 (support and markA), and https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168GateAuditReceipt.lean#L175-L192 (no_six).

import Mathlib
open MeasureTheory Finset

theorem primeGaps168_six_zero_cells (m : ℕ) (a : ℝ)
    (hcell : (m = 3 ∧ a ∈ ({0.42045, 0.42184, 0.42326, 0.42448, 0.42665} : Set ℝ)) ∨
             (m = 4 ∧ a = 0.44062))
    {X : Type} [MeasurableSpace X] (μ : Measure X)
    (t : X → Fin (m + m) → ℝ) (f : X → ℝ)
    (hs : ∀ x, f x ≠ 0 →
      (∑ i, t x i) = 1 ∧ (∀ i, 1 - 2*a ≤ t x i) ∧
      ∀ D : Finset (Fin (m + m)), (∑ i ∈ D, t x i) < a ∨
        1 - a < ∑ i ∈ D, t x i) :
    f = 0 ∧ (∫ x, f x ∂μ) = 0  := by sorry
