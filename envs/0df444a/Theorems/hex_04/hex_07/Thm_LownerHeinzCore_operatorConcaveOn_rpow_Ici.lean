-- Prove2me | Theorems.hex_04.hex_07.Thm_LownerHeinzCore_operatorConcaveOn_rpow_Ici
-- name    : LownerHeinzCore.operatorConcaveOn_rpow_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:48.948941+00:00
-- url     : https://prove2.me/theorems/0407bdfd-5e77-5b07-91a6-88a69b39d7bd
-- title:
--   Lowner Heinz Core: operator Concave On rpow Ici
-- statement:
--   Concavity of powers between zero and one
--   (Carlen 2010, Theorem 2.6, second clause; proof using Lemma 2.8, formula (2.6))
--
--   For $0 \leq p \leq 1$, the
--   function $f(t)=t^p$ is operator concave.
--   \emph{Lean deviation}: stated as $x \mapsto x^p$ operator concave on $[0,\infty)$ in the
--   sense of `OperatorConcaveOn`, over a unital $C^*$-algebra rather than matrices.
--
--   Proof: Carlen (2010), proof of Theorem 2.6: for $0<p<1$, Lemma 2.8 gives
--   \[
--     A^p = \frac{\sin(\pi p)}{\pi}
--       \int_0^\infty t^p\left(\frac1t-\frac1{t+A}\right)\,\mathrm{d}t .
--   \]
--   By Lemma 2.7 the shifted reciprocal makes each integrand operator concave, and positive
--   weighted sums of operator-concave functions are operator concave; the endpoint cases are
--   trivial.
--   \emph{Lean deviation}: the formal proof uses Mathlib's integral representation for real
--   powers, proves concavity of the ratio integrand through `operatorConcaveOn_ratio_add_t_Ici`, and
--   integrates concave functions with
--   \texttt{MeasureTheory.integral\_concaveOn\_of\_integrand\_ae}, and handles $p=0,1$
--   separately.
--
--   Source: this paper, arXiv:2607.05492v1, formalization of the main results in §3 (no individual paper
--   theorem number is assigned).
--   Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
--   Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6 / Lemma 2.8. Correspondence restricted to
--   the exponent range and domain of this declaration.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/RpowZeroOne.lean#L404-L463
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/RpowZeroOne.lean#L404-L463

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

theorem LownerHeinzCore.operatorConcaveOn_rpow_Ici : ∀ p ∈ Set.Icc (0 : ℝ) 1,
    OperatorConcaveOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x ↦ x ^ p) := by sorry
