-- Prove2me | Theorems.hex_05.hex_ae.Thm_ProperEqExtensive_L56_clauses_iff_values
-- name    : ProperEqExtensive.L56.clauses_iff_values
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:55:55.599219+00:00
-- url     : https://prove2.me/theorems/05aedfa9-7bc4-54f0-8a11-6237ee5be637
-- title:
--   Lemma 5.6: the gate clauses hold iff $y$ equals the circuit's gate values
-- statement:
--   This is the soundness and completeness of the gate-clause encoding in the proof of Lemma 5.6.
--
--   Let $C$ be a well-formed arithmetic circuit: every gate uses only earlier gates, and every input gate reads an existing input. Its gates are $+,-,\times,\max,\min$, rational constants and inputs. Fix an input assignment $\tilde x$, and let $v_i(\tilde x)$ denote the value computed at gate $i$. For any assignment $y$ of reals to the gates,
--
--   $$\mathrm{Clauses}(C,\tilde x,y)\iff y[i]=v_i(\tilde x)\ \text{ for every gate } i .$$
--
--   Here the clause of a $\max$ gate is the pair of implications $(y[a]\ge y[b]\Rightarrow y[i]=y[a])\wedge(y[b]\ge y[a]\Rightarrow y[i]=y[b])$, and dually for $\min$. In particular the existential formula $\exists y\,\bigl(\mathrm{Clauses}(C,\tilde x,y)\wedge\|\tilde x-y[\mathrm{out}]\|_2^2\le(\epsilon')^2\bigr)$ holds exactly when $\tilde x$ is an $\epsilon'$-almost fixed point of the function computed by $C$. This justifies the formula $\mathrm{AlmostFP}(x,\epsilon,\epsilon')$ in the proof of Lemma 5.6.
--
--   **Formalization Note** $v_i(\tilde x)$ is the $i$-th entry of `C.values inp` (gate values by left fold). The clause predicate is `Circuit.Clauses` from `Definitions.Def_ProperEqExtensive_L56Clauses`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 5.6 (definition of AlmostFP via gate clauses), p. 15 (PDF p. 17).

import Mathlib
import Definitions.hex_df.hex_cd.Def_ProperEqExtensive_L56Clauses

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem clauses_iff_values (C : Circuit) (hC : C.WellFormed) (inp y : ℕ → ℝ) :
    C.Clauses inp y ↔ ∀ i, i < C.gates.length → y i = (C.values inp).getD i 0 := by sorry

end ProperEqExtensive.L56
