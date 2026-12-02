-- Prove2me | Theorems.hex_3c.hex_13.Thm_LownerHeinzCore_one_div_add_t_operatorAntitoneOn_Ici
-- name    : LownerHeinzCore.one_div_add_t_operatorAntitoneOn_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:38.55002+00:00
-- url     : https://prove2.me/theorems/3c13e7ad-1f7d-5272-b94f-a4559b415d7c
-- title:
--   Lowner Heinz Core: one div add t operator Antitone On Ici
-- statement:
--   Shifted reciprocal antitonicity
--   (Carlen 2010, proof of Theorem 2.6, shifted form of Lemma 2.7; integrand of Lemma 2.8, formula
--   (2.5))
--
--   By Lemma 2.7, the map
--   $A \mapsto -(t+A)^{-1}$ is operator monotone; this is the shifted reciprocal appearing in
--   the integrand of (2.5).
--   \emph{Lean deviation}: this node records the equivalent decreasing form:
--   for every $t>0$, $x \mapsto 1/(x+t)$ is operator antitone on $[0,\infty)$ in the sense of
--   `OperatorAntitoneOn`.
--
--   Proof: Carlen (2010): the assertion is Lemma 2.7 applied after translating the positive
--   matrix variable by $tI$; adding $tI$ puts $t+A$ in the strictly positive cone.
--   \emph{Lean deviation}: the formal proof performs the shift in continuous functional
--   calculus and then applies \texttt{CStarAlgebra.inv\_le\_inv} through \texttt{cfcUnits},
--   instead of appealing to a separate translated matrix lemma.
--
--   Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
--   Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6 / Lemma 2.7. Correspondence restricted to
--   the exponent range and domain of this declaration.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Reciprocal.lean#L444-L474
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Reciprocal.lean#L444-L474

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
omit [Nontrivial (𝓐)] [NonnegSpectrumClass ℝ 𝓐]

theorem LownerHeinzCore.one_div_add_t_operatorAntitoneOn_Ici :
  ∀ t : ℝ, 0 < t →
    OperatorAntitoneOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ 1 / (x + t)) := by sorry
