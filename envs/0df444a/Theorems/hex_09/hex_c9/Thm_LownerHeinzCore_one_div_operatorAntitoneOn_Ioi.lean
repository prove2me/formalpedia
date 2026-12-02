-- Prove2me | Theorems.hex_09.hex_c9.Thm_LownerHeinzCore_one_div_operatorAntitoneOn_Ioi
-- name    : LownerHeinzCore.one_div_operatorAntitoneOn_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:32.478157+00:00
-- url     : https://prove2.me/theorems/09c9be00-b4e4-5e71-860b-3583fd5b5e9a
-- title:
--   Lowner Heinz Core: one div operator Antitone On Ioi
-- statement:
--   Reciprocal antitonicity
--   (Carlen 2010, Lemma 2.7, equivalent antitone form of its monotonicity part)
--
--   The function $f(t)=t^{-1}$ is operator convex,
--   and the function $f(t)=-t^{-1}$ is operator monotone.
--   \emph{Lean deviation}: this node records the equivalent decreasing form: $x \mapsto 1/x$
--   is operator antitone on $(0,\infty)$ in the sense of `OperatorAntitoneOn`,
--   over a unital $C^*$-algebra rather than matrices.
--
--   Proof: Carlen (2010), proof of Lemma 2.7: for monotonicity, take
--   $A,B \in \mathbf{H}_n^+$ and set $C=A^{-1/2}BA^{-1/2}$. Then
--   \[
--     A^{-1}-(A+B)^{-1}
--       = A^{-1/2}\bigl[I-(I+C)^{-1}\bigr]A^{-1/2}.
--   \]
--   Since $C \in \mathbf{H}_n^+$, also $I-(I+C)^{-1} \in \mathbf{H}_n^+$, so the displayed
--   difference is positive; this proves that $-t^{-1}$ is operator monotone, equivalently that
--   $t^{-1}$ is decreasing.
--   \emph{Lean deviation}: the formal proof works directly in the fixed $C^*$-algebra using
--   \texttt{cfcUnits} to identify the functional calculus inverse and
--   \texttt{CStarAlgebra.inv\_le\_inv} to obtain the inverse-order inequality.
--
--   Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
--   Contemporary Mathematics 529 (2010), 73–140, Lemma 2.7. Correspondence restricted to the exponent
--   range and domain of this declaration.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Reciprocal.lean#L65-L94
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Reciprocal.lean#L65-L94

import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial 𝓐] [NonnegSpectrumClass ℝ 𝓐]

theorem LownerHeinzCore.one_div_operatorAntitoneOn_Ioi :
    OperatorAntitoneOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ 1 / x) := by sorry
