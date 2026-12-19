-- Prove2me | Theorems.hex_39.hex_da.Thm_MixedPB_value_based_full_or_partial_funding
-- name    : MixedPB.value_based_full_or_partial_funding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:47:26.489034+00:00
-- url     : https://prove2.me/theorems/39dac8ee-a114-553b-8375-c5ada1d791d7
-- title:
--   Value-Based: full funding iff $v(p)\ge v^*$
-- statement:
--   **Value-Based funds projects of value at least $v^*$ fully, and the others partially.**
--
--   Let $I$ be a participatory-budgeting instance with an additive satisfaction function $\mu>0$, and let $v(p)=|N_p|\mu(p)/c(p)$ be the value of project $p$. Under the Value-Based method with threshold value $v^*$, every supporter of $p\in P_0$ contributes $\mu(p)/\max\{v(p),v^*\}$ towards $p$, so the total contribution towards $p$ is
--
--   $$
--   \Pi(p)=\sum_{i\in N_p}\frac{\mu(p)}{\max\{v(p),v^*\}} .
--   $$
--
--   Then:
--
--   1. if $v(p)\ge v^*$, each supporter pays $c(p)/|N_p|$, exactly as under Equal-Split, and $\Pi(p)=c(p)$, so $p$ is fully funded;
--   2. if $v(p)<v^*$, then $\Pi(p)<c(p)$, so $p$ is only partially funded.
--
--   This is the remark after the definition of the Value-Based method in Section 3: "any project $p\in P_0$ with value $v(p)\ge v^*$ is fully funded, identically to the Equal-Split method, and any project with $v(p)<v^*$ is partially funded".
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Section 3, Method 4 (Value-Based), PDF p. 9: "Thus, any project p in P0 with value v(p) >= v* is fully funded, identically to the Equal-Split method, and any project with v(p) < v* is partially funded."

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

theorem value_based_full_or_partial_funding {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (vstar : ℝ) (p : P) :
    (vstar ≤ projectValue I μ p →
      μ p / max (projectValue I μ p) vstar = I.cost p / (supporters I p).card ∧
      ∑ _i ∈ supporters I p, μ p / max (projectValue I μ p) vstar = I.cost p) ∧
    (projectValue I μ p < vstar →
      ∑ _i ∈ supporters I p, μ p / max (projectValue I μ p) vstar < I.cost p) := by sorry

end MixedPB
