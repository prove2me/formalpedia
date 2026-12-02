-- Prove2me | Theorems.hex_07.hex_96.Thm_LownerHeinzCore_power_Icc_zero_one_operatorMonotoneOn_Ici
-- name    : LownerHeinzCore.power_Icc_zero_one_operatorMonotoneOn_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:48.265993+00:00
-- url     : https://prove2.me/theorems/079600a3-b943-57a3-9893-d1934d23715c
-- title:
--   Lowner Heinz Core: power Icc zero one operator Monotone On Ici
-- statement:
--   Löwner–Heinz power monotonicity
--   (Carlen 2010, Theorem 2.6, second clause; proof using Lemma 2.8, formula (2.6))
--
--   For $0 \leq p \leq 1$, the
--   function $f(t) = t^p$ is operator monotone.
--   \emph{Lean deviation}: stated as — $x \mapsto x^p$ is operator monotone on $[0, \infty)$
--   in the sense of `OperatorMonotoneOn`, over a unital $C^*$-algebra rather than
--   matrices.
--
--   Proof: Carlen (2010), proof of Theorem 2.6: by the integral formula (2.6) of Lemma 2.8,
--   $A^p = \frac{\sin(\pi p)}{\pi} \int_0^\infty t^p \bigl(\tfrac{1}{t} -
--   \tfrac{1}{t+A}\bigr)\,\mathrm{d}t$ for $0 < p < 1$; each integrand
--   $A \mapsto \tfrac{1}{t} - \tfrac{1}{t+A}$ is operator monotone by (the shifted form of)
--   Lemma 2.7, and weighted sums with positive weights preserve operator monotonicity.
--   \emph{Lean deviation}: the formal proof obtains this clause directly from Mathlib's
--   \texttt{CFC.rpow\_le\_rpow}; the integral route in Carlen (2010) is instead followed for the
--   companion concavity clause.
--
--   Source: this paper, arXiv:2607.05492v1, formalization of the main results in §3 (no individual paper
--   theorem number is assigned).
--   Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
--   Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6 / Lemma 2.8. Correspondence restricted to
--   the exponent range and domain of this declaration.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/RpowZeroOne.lean#L205-L218
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/RpowZeroOne.lean#L205-L218

import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
import Definitions.hex_3f.hex_98.Def_Quantum_TraceInequality_LownerHeinz_RpowZeroOne
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial (𝓐)]

theorem LownerHeinzCore.power_Icc_zero_one_operatorMonotoneOn_Ici : ∀ p ∈ Set.Icc (0 : ℝ) 1,
    OperatorMonotoneOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x ↦ x ^ p) := by sorry
