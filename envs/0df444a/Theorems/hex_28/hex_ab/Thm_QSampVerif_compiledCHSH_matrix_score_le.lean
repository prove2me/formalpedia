-- Prove2me | Theorems.hex_28.hex_ab.Thm_QSampVerif_compiledCHSH_matrix_score_le
-- name    : QSampVerif.compiledCHSH_matrix_score_le
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-02T20:47:28.711611+00:00
-- url     : https://prove2.me/theorems/28abcb10-e6ea-5e5e-8520-e1d3f35ace1b
-- title:
--   Compiled CHSH score bound from the anticommutator effect
-- statement:
--   Let $F,G$ be Hermitian reflections, with two normalized families of subnormalized answer states and signs for their decoded answers. If the two outcome-forgotten states differ by at most $\eta$ when tested by the effect $(2I+GF+FG)/4$, then the compiled CHSH winning probability is at most $1/2+\sqrt{2}/4+\eta/(4\sqrt{2})$.
-- source:
--   Holler and Natarajan, arXiv:2609.38060, equations (4.48)–(4.49). The compiled test is used in Section 12 of Chung, Cojocaru, Lee, and Lin, Classical Verification of Quantum Sampling with Negligible Error.

import Definitions.hex_b8.hex_61.Def_QSampVerif_refMass

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix MatrixOrder ComplexOrder

theorem compiledCHSH_matrix_score_le {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A]
    (F G : Matrix A A ℂ) (hF' : Fᴴ = F) (hG' : Gᴴ = G)
    (hF : F * F = 1) (hG : G * G = 1) (ρ σ : I → Matrix A A ℂ)
    (s t : I → ℝ) (hs : ∀ i, s i * s i = 1) (ht : ∀ i, t i * t i = 1)
    (hρ : (∑ i, ρ i).trace.re = 1) (hσ : (∑ i, σ i).trace.re = 1)
    (hρpos : ∀ i, (ρ i).PosSemidef) (hσpos : ∀ i, (σ i).PosSemidef) (η : ℝ)
    (hHide :
      let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix A A ℂ) + (G * F + F * G))
      |(E * (∑ i, ρ i)).trace.re - (E * (∑ i, σ i)).trace.re| ≤ η) :
    1 / 2 + ((∑ i, s i * ((G + F) * ρ i).trace.re) +
      (∑ i, t i * ((G - F) * σ i).trace.re)) / 8 ≤
        1 / 2 + Real.sqrt 2 / 4 + η / (4 * Real.sqrt 2) := by sorry

end QSampVerif
