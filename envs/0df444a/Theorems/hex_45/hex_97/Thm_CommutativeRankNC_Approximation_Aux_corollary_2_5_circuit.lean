-- Prove2me | Theorems.hex_45.hex_97.Thm_CommutativeRankNC_Approximation_Aux_corollary_2_5_circuit
-- name    : CommutativeRankNC.Approximation.Aux.corollary_2_5_circuit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:15:16.265049+00:00
-- url     : https://prove2.me/theorems/45971ba1-beaf-429f-99ab-e0b5e8468eae
-- title:
--   Corollary 2.5 (circuit part): uniform enumeration of the sign family
-- statement:
--   This is the enumeration clause of Corollary 2.5.
--
--   For every fixed $t$ there is one logspace-uniform Boolean $\mathrm{NC}^2$ circuit family which, on the unary input $1^m$, outputs the complete table of the sign family $H_{m,t}$: for every seed $a\in\mathbb F_q^t$ in the fixed seed order, the $m$ sign bits
--   $$\epsilon_i(a)=\operatorname{Tr}\bigl(p_a(\alpha_i)\bigr),\qquad i=0,\dots,m-1,$$
--   with repetitions retained.
--
--   **Formalization Note** The table is `signTableCode m t`; the statement holds for all $m$ (for $m\le1$ the field has two elements).
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC (STOC 2027 #458), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/458.pdf, Corollary 2.5, p.11; construction §2.2.3 pp.10–11

import Definitions.hex_a6.hex_d2.Def_CommutativeRankNC_Approximation_ConstructionCodes

namespace CommutativeRankNC.Approximation

theorem Aux.corollary_2_5_circuit (t : ℕ) :
    ∃ F : (N : ℕ) → BooleanCircuit N, BooleanNC 2 F ∧
      ∀ m : ℕ, booleanEval (F m) (List.replicate m true) = signTableCode m t := by sorry

end CommutativeRankNC.Approximation
