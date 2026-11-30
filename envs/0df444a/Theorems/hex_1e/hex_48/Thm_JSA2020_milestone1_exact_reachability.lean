-- Prove2me | Theorems.hex_1e.hex_48.Thm_JSA2020_milestone1_exact_reachability
-- name    : JSA2020.milestone1_exact_reachability
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-28T12:20:05.377273+00:00
-- url     : https://prove2.me/theorems/1e48c408-ec5a-594b-a15b-53f87be67ca0
-- title:
--   Exact reachable-state characterization of $G_{06} \parallel S_{17} \parallel S_{02}$ (9 of 27 states)
-- statement:
--   Let $P = \{\mathsf{enabled}, \mathsf{disabled}, \mathsf{scheduling}\}$ be the preemption-control states of $G_{06}$, let $I = \{\mathsf{noIRQ}, \mathsf{masked}, \mathsf{handling}\}$ be the IRQ states of $S_{17}$, and let $\Phi = \{\mathsf{enabled}, \mathsf{oneDisabled}, \mathsf{disabled}\}$ be the counting phases of $S_{02}$. The full wakeup product $\mathcal{P} = G_{06} \parallel S_{17} \parallel S_{02}$ has $3 \times 3 \times 3 = 27$ states $(p, i, s) \in P \times I \times \Phi$.
--
--   Let $\varphi : P \times I \to \Phi$ count the disabled controls,
--   $$
--   \varphi(p, i) = \begin{cases}
--   \mathsf{enabled} & p = \mathsf{enabled} \land i = \mathsf{noIRQ}, \\
--   \mathsf{oneDisabled} & (p \neq \mathsf{enabled} \land i = \mathsf{noIRQ}) \lor (p = \mathsf{enabled} \land i \neq \mathsf{noIRQ}), \\
--   \mathsf{disabled} & p \neq \mathsf{enabled} \land i \neq \mathsf{noIRQ}.
--   \end{cases}
--   $$
--
--   This theorem asserts the exact reachability characterization:
--
--   $$
--   \bigl(\exists w \in \Sigma_W^*,\; \hat\delta_{\mathcal P}(w) = (p, i, s)\bigr) \;\iff\; s = \varphi(p, i),
--   $$
--
--   so precisely $9$ of the $27$ product states are reachable: the consistent triples listed in `wakeupReachableList` (one per cell of the $P \times I$ grid, $\mathsf{oneDisabled}$ appearing $4$ times and $\mathsf{disabled}$ appearing $4$ times). The other $18$ triples are unreachable. Both directions are covered: soundness by invariant induction over executable words, completeness by explicit witness words for each of the nine states.
-- source:
--   ISORC 2019 Figs. 10-12 (p. 7) & JSA 2020 Figs. 17-19 (pp. 23-24). https://retis.santannapisa.it/~tommaso/publications/Elsevier-JSA-2020.pdf#page=23 . https://github.com/kmehltretter82/linux-rv-lean/blob/main/LinuxRV/ThreadSync.lean

import Definitions.hex_0a.hex_b4.Def_JSA2020_SyncModel
import Definitions.hex_6f.hex_d1.Def_JSA2020_WakeupM1
open RamadgeWonham.Shared CassandrasLafortune

namespace JSA2020
theorem milestone1_exact_reachability :
    (∀ q : WakeupControls × Phase, wakeupReachable q ↔ wakeupConsistent q) ∧
    (∀ q : WakeupControls × Phase, wakeupReachable q ↔ q ∈ wakeupReachableList) ∧
    wakeupReachableList.length = 9 := by sorry
end JSA2020
