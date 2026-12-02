-- Prove2me | Theorems.hex_47.hex_c4.Thm_LownerHeinzCore_power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi
-- name    : LownerHeinzCore.power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:26.014221+00:00
-- url     : https://prove2.me/theorems/47c4d6fa-84af-5416-bf19-c94fdb7389ec
-- title:
--   Lowner Heinz Core: power Icc neg one zero neg operator Monotone On Ioi
-- statement:
--   Monotonicity of sign-reversed negative powers
--   (Carlen 2010, Theorem 2.6, first clause; proof using Lemma 2.8, formula (2.5))
--
--   For $-1 \leq p \leq 0$, the
--   function $f(t)=-t^p$ is operator monotone.
--   \emph{Lean deviation}: stated as $x \mapsto -x^p$ operator monotone on $(0,\infty)$ in the
--   sense of `OperatorMonotoneOn`, over a unital $C^*$-algebra rather than matrices.
--
--   Proof: Carlen (2010), proof of Theorem 2.6: for $-1<p<0$, Lemma 2.8 gives
--   \[
--     A^p = \frac{\sin(\pi(p+1))}{\pi}
--       \int_0^\infty t^p\frac1{t+A}\,\mathrm{d}t .
--   \]
--   Since Lemma 2.7 makes $A \mapsto -(t+A)^{-1}$ operator monotone and the weights are
--   positive, $A \mapsto -A^p$ is operator monotone; the endpoint cases $p=-1,0$ are covered
--   by Lemma 2.7 and triviality.
--   \emph{Lean deviation}: the formal proof derives the result from the already-formalized
--   $0 \leq q \leq 1$ monotonicity for $x^q$ with $q=-p$ from
--   `power_Icc_zero_one_operatorMonotoneOn_Ici`, then composes with the reciprocal and uses
--   `one_div_operatorAntitoneOn_Ioi`, rather than using the integral representation (2.5) directly.
--
--   Source: this paper, arXiv:2607.05492v1, formalization of the main results in §3 (no individual paper
--   theorem number is assigned).
--   Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
--   Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6. Correspondence restricted to the exponent
--   range and domain of this declaration.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/NegPow.lean#L105-L131
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/NegPow.lean#L105-L131

import Definitions.hex_8e.hex_6b.Def_Quantum_TraceInequality_LownerHeinz_RpowOneTwo
import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial 𝓐]

theorem LownerHeinzCore.power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi : ∀ p ∈ Set.Icc (-1 : ℝ) 0,
    OperatorMonotoneOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x ↦ -(x ^ p)) := by sorry
