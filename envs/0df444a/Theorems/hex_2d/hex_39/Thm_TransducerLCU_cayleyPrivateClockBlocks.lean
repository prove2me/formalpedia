-- Prove2me | Theorems.hex_2d.hex_39.Thm_TransducerLCU_cayleyPrivateClockBlocks
-- name    : TransducerLCU.cayleyPrivateClockBlocks
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-13T14:25:27.487567+00:00
-- url     : https://prove2.me/theorems/2d39e5b8-f857-584e-9e6f-ec928188f622
-- title:
--   Clock elimination blocks before Cayley feedback
-- statement:
--   Split the Cayley clock's private coordinates into the clock-zero complement and the slot sector. If all branch outputs are Hermitian and the maximum clock length is $c\ge1$, the private block has the form
--   $$
--   \begin{bmatrix} iH & iE\\ F & T\end{bmatrix},\qquad R=(I-T)^{-1},\qquad
--   \|R\|\le c,\quad \|ER\|,\|RF\|\le\sqrt c,\quad H+ERF=(H+ERF)^\dagger .
--   $$
--   Here $R$ exists, and the block identities supply the hypotheses needed for the Cayley Schur complement.
-- source:
--   Auxiliary statement for arXiv:2609.40073v1, Sections 3 and 4.

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.cayleyPrivateClockBlocks
    {Sys Sig Ix : Type} [Fintype Sys] [DecidableEq Sys] [Fintype Sig]
    [DecidableEq Sig] [Fintype Ix] [DecidableEq Ix] (i0 : Ix) (sig0 : Sig) {r : ℕ}
    (D : SharedCircuits (Sig × Sys) Ix r) (hC : 1 ≤ D.Cmax)
    (Up : Matrix Ix Ix ℂ) (hUp : Up ∈ Matrix.unitaryGroup _ ℂ)
    (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ)
    (hP : ∀ i, P i ∈ Matrix.unitaryGroup _ ℂ)
    (hHerm : ∀ j, (D.U P j)ᴴ = D.U P j) :
    let A := CayRest (Sys := Sys) i0 sig0
    let B := D.SelIdx × (Sig × Sys)
    ∃ (H : Matrix A A ℂ) (E : Matrix A B ℂ) (F : Matrix B A ℂ) (T : Matrix B B ℂ),
      tBlock (cayleySplit D i0 sig0 Up P) = Matrix.fromBlocks (Complex.I • H) (Complex.I • E) F T ∧
      IsUnit (1 - T) ∧ ‖(1 - T)⁻¹‖ ≤ D.Cmax ∧
      ‖E * (1 - T)⁻¹‖ ≤ Real.sqrt D.Cmax ∧
      ‖(1 - T)⁻¹ * F‖ ≤ Real.sqrt D.Cmax ∧
      (H + E * (1 - T)⁻¹ * F).IsHermitian := by sorry
