-- Prove2me | Theorems.hex_44.hex_37.Thm_ProperEqExtensive_L56_printed_refinedFP_fails
-- name    : ProperEqExtensive.L56.printed_refinedFP_fails
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:33:52.089665+00:00
-- url     : https://prove2.me/theorems/4437c332-a1d7-50f8-a975-e0b121235723
-- title:
--   Lemma 5.6 proof: printed RefinedFP makes AlmostNearBound unsatisfiable
-- statement:
--   The formula $\mathrm{AlmostNearBound}_\delta(\epsilon,\epsilon')$, as printed in the proof of Lemma 5.6 of the source, is never satisfied in general, because the printed predicate $\mathrm{RefinedFP}$ is too strong.
--
--   The source defines
--   $$
--   \mathrm{RefinedFP}(x') :\equiv \forall \epsilon''>0\ \exists x'':\ \mathrm{AlmostFP}(x'',\epsilon'',0)\ \wedge\ \|x'-x''\|_2^2\le(\epsilon'')^2 ,
--   $$
--   that is, for every $\epsilon''$ there must be an exact fixed point of $F_{\epsilon''}$ within distance $\epsilon''$ of $x'$. It then asserts that
--   $$
--   \forall x\ \exists x':\ \neg\mathrm{AlmostFP}(x,\epsilon,\epsilon')\ \vee\ \bigl(\mathrm{RefinedFP}(x')\wedge\|x-x'\|_2^2\le\delta^2\bigr)
--   $$
--   holds for suitable small $\epsilon,\epsilon'>0$.
--
--   **Claim.** Let $F_\epsilon(x)=x+\epsilon-x^2$ on the domain $D=[0,1]$; this is a circuit with one addition, one subtraction and one multiplication gate. For every $\delta$, every $\epsilon\in(0,1]$, every $\epsilon'>0$, and every $t>0$, the displayed statement fails. It fails even when $\mathrm{RefinedFP}$ is weakened to quantify only over $\epsilon''\in(0,t)$.
--
--   The fixed points of $F_\epsilon$ in $[0,1]$ are $x=\sqrt\epsilon$, which approach the limit point $0$ only at rate $\sqrt\epsilon\gg\epsilon$. Hence no point $x'$ is within distance $\epsilon''$ of the fixed point $\sqrt{\epsilon''}$ for all small $\epsilon''$, while $x=\sqrt\epsilon$ is an exact fixed point. A faithful formula replaces $\mathrm{RefinedFP}(x')$ by "$x'$ is a limit point of fixed points", i.e. $\forall\eta>0\ \exists\epsilon''\in(0,\eta)\ \exists x'':\ \mathrm{AlmostFP}(x'',\epsilon'',0)\wedge\|x'-x''\|_2<\eta$. This is the form used in `ProperEqExtensive.L56.effective_circuit`.
--
--   **Formalization Note** $\mathrm{AlmostFP}(x,\epsilon,\epsilon')$ is written as $|x_1-F(\epsilon,x)|^2\le\epsilon'^2$ together with $x_1\in[0,1]$, which is equivalent to the source's existential formula by `ProperEqExtensive.L56.almostFP_iff`. Input $0$ carries $\epsilon$ and input $1$ carries $x$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 5.6 (PDF p. 17), formulas AlmostNearBound and RefinedFP.

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem printed_refinedFP_fails :
    ∃ F : Circuit, F.HasShape 2 1 ∧
    ∀ (δ ε ε' t : ℝ), 0 < ε → ε ≤ 1 → 0 < ε' → 0 < t →
      ¬ ∀ x : ℕ → ℝ, x 1 ∈ Set.Icc (0 : ℝ) 1 → ∃ x' : ℕ → ℝ,
        ¬ ((x 1 - F.outVal (Function.update x 0 ε) 0) ^ 2 ≤ ε' ^ 2) ∨
        ((∀ ε'' : ℝ, 0 < ε'' → ε'' < t → ∃ x'' : ℕ → ℝ, x'' 1 ∈ Set.Icc (0 : ℝ) 1 ∧
            F.outVal (Function.update x'' 0 ε'') 0 = x'' 1 ∧ (x' 1 - x'' 1) ^ 2 ≤ ε'' ^ 2) ∧
          (x 1 - x' 1) ^ 2 ≤ δ ^ 2) := by sorry

end ProperEqExtensive.L56
