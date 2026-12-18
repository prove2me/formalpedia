-- Prove2me | Theorems.hex_0c.hex_71.Thm_KIIDEdgeMatch_calc_eopt_hard_instance
-- name    : KIIDEdgeMatch.calc_eopt_hard_instance
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:39.416179+00:00
-- url     : https://prove2.me/theorems/0c71c096-a777-5679-a40e-241d4cc57ded
-- title:
--   Appendix B — calculation of E[OPT] in the hard instance K₄: E[OPT] = 14707/7776 > 1.891332
-- statement:
--   **Calculation of $\mathbb E[\mathrm{OPT}]$ in the hard instance.** On the type-graph $K_4$ with $m = 6$ KIID arrivals, let $A_1$ be the event that all online edges share a common endpoint and $A_2$ the event that the online edges form a triangle. Then $\mathrm{OPT} = 1$ iff $A_1$ or $A_2$ happens; $\Pr[A_1] = 485/7776$; $\Pr[A_2] = 5/108$; $A_1$ and $A_2$ are disjoint; $\Pr[\mathrm{OPT} = 1] = 845/7776$ and $\Pr[\mathrm{OPT}=2] = 1-845/7776$; $\mathbb E[\mathrm{OPT}] = 845/7776 + 2(1-845/7776)$, and $\mathbb E[\mathrm{OPT}] > 1.891332$.
--
--   Differences from the source:
--   - reading: 'the online edges form a triangle' → the set of arrived edge types equals the three edge types among some three vertices; reason: a triangle is the edge set of three vertices of K₄; the paper's count of A₂ requires each of the three edges to appear
--   - reading: E[OPT] = Pr[OPT = 1] + 2·Pr[OPT = 2] = 845/7776 + 2·(1 − 845/7776) → separate conjuncts Pr[OPT = 2] = 1 − 845/7776 and E[OPT] = 845/7776 + 2·(1 − 845/7776); reason: the display uses OPT ∈ {1, 2} and Pr[OPT = 2] = 1 − Pr[OPT = 1]
--   - encoding: Pr over the 6 online edges → uniform probability `prob 6` over Fin 6 → edge types of K₄; reason: KIID arrivals with m = 6
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Appendix B, Calculation of E[OPT] in the Hard Instance, pp. 26–27 (PDF 27–28)

import Mathlib
import Definitions.hex_d0.hex_e3.Def_KIIDEdgeMatch_Core_Arrivals
import Definitions.hex_31.hex_71.Def_KIIDEdgeMatch_Core_OnlineAlg
import Definitions.hex_8c.hex_46.Def_KIIDEdgeMatch_Hard_K4

namespace KIIDEdgeMatch

open Classical

/-- **Calculation of `E[OPT]` in the hard instance** (arXiv:2606.16537v1, Appendix B, p. 26–27,
PDF 27–28). On `K₄` with `m = 6` KIID arrivals, let `A₁` be the event that all online edges share a
common endpoint and `A₂` the event that the online edges form a triangle (the set of arrived types is
the edge set of a triangle). Then `OPT = 1` iff `A₁` or `A₂` happens, `Pr[A₁] = 485/7776`,
`Pr[A₂] = 5/108`, `A₁` and `A₂` are disjoint, `Pr[OPT = 1] = 845/7776`, `Pr[OPT = 2] = 1 − 845/7776`,
`E[OPT] = 845/7776 + 2·(1 − 845/7776)`, and `E[OPT] > 1.891332`. -/
theorem calc_eopt_hard_instance :
    let A₁ : (Fin 6 → K4Edge) → Prop := fun ω => ∃ u : Fin 4, ∀ i, u ∈ K4.ends (ω i)
    let A₂ : (Fin 6 → K4Edge) → Prop := fun ω => ∃ S : Finset (Fin 4), S.card = 3 ∧
      Finset.univ.image ω = Finset.univ.filter fun e : K4Edge => ∀ v ∈ K4.ends e, v ∈ S
    (∀ ω, K4.opt ω = 1 ↔ A₁ ω ∨ A₂ ω) ∧
      prob 6 A₁ = 485 / 7776 ∧ prob 6 A₂ = 5 / 108 ∧ (∀ ω, ¬ (A₁ ω ∧ A₂ ω)) ∧
      prob 6 (fun ω => K4.opt ω = 1) = 845 / 7776 ∧
      prob 6 (fun ω => K4.opt ω = 2) = 1 - 845 / 7776 ∧
      K4.expOpt = 845 / 7776 + 2 * (1 - 845 / 7776) ∧ (1.891332 : ℝ) < K4.expOpt := by sorry

end KIIDEdgeMatch
