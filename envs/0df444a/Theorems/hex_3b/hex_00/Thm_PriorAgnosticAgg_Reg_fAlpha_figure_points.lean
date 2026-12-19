-- Prove2me | Theorems.hex_3b.hex_00.Thm_PriorAgnosticAgg_Reg_fAlpha_figure_points
-- name    : PriorAgnosticAgg.Reg_fAlpha_figure_points
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:31:36.615002+00:00
-- url     : https://prove2.me/theorems/3b00a824-bb76-5011-ae11-2aee3dfd21c5
-- title:
--   Six certified points of Figures 1–2 for $\mathrm{Reg}[f_\alpha]$
-- statement:
--   Figures 1 and 2 of the paper plot the worst-case regret of the log-odds aggregator $f_\alpha$ (Definition 3.1) as a function of $\alpha$. Figure 1 covers all state spaces, $\mathrm{Reg}_{\Pi^{CI}}[f_\alpha]$, with minimum $\approx0.025512$ at $\alpha\approx0.585$. Figure 2 covers the known state space $\{0,1\}$, $\mathrm{Reg}_{\Pi^{CI}_{\{0,1\}}}[f_\alpha]$, with minimum $\approx0.022599$ at $\alpha\approx0.517$.
--
--   This theorem certifies six points of these curves, as lower bounds on the paper's worst-case regret itself:
--
--   1. $\mathrm{Reg}_{\Pi^{CI}}[f_1]\ge0.04179$;
--   2. $\mathrm{Reg}_{\Pi^{CI}}[f_{1/2}]\ge0.0295$;
--   3. $\mathrm{Reg}_{\Pi^{CI}}[f_{0.585}]\ge0.025511$, so Theorem 3.2's bound $0.025512$ is tight to within $10^{-6}$;
--   4. $\mathrm{Reg}_{\Pi^{CI}_{\{0,1\}}}[f_1]\ge0.03817$;
--   5. $\mathrm{Reg}_{\Pi^{CI}_{\{0,1\}}}[f_{1/2}]\ge0.02289$;
--   6. $\mathrm{Reg}_{\Pi^{CI}_{\{0,1\}}}[f_{0.5168}]\ge0.022598$, so Proposition 3.5's bound $0.022599$ is tight to within $10^{-6}$.
--
--   In particular, both curves rise on each side of the reported minimizer. Naive log-odds pooling ($\alpha=1$), which double counts the prior, is far from optimal.
--
--   **Formalization Note** $\mathrm{Reg}_{\Pi^{CI}}$ is `RegCI` and the known-state class is `fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1`, both with values in `EReal`. Each point comes from an explicit binary-signal instance proved earlier on the platform, combined with realizability of binary-signal structures.
-- source:
--   arXiv:2604.24517v2, Figure 1 (p. 12), Figure 2 (p. 16), Theorem 3.2 (p. 10), Proposition 3.5 (p. 15); f_α from Definition 3.1, p. 8

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem Reg_fAlpha_figure_points :
    ((0.04179 : ℝ) : EReal) ≤ RegCI.{u} (fAlpha 1) ∧
    ((0.0295 : ℝ) : EReal) ≤ RegCI.{u} (fAlpha (1 / 2)) ∧
    ((0.025511 : ℝ) : EReal) ≤ RegCI.{u} (fAlpha 0.585) ∧
    ((0.03817 : ℝ) : EReal) ≤ Reg.{u} (fAlpha 1) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((0.02289 : ℝ) : EReal) ≤ Reg.{u} (fAlpha (1 / 2)) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((0.022598 : ℝ) : EReal) ≤ Reg.{u} (fAlpha 0.5168) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by sorry
end PriorAgnosticAgg
