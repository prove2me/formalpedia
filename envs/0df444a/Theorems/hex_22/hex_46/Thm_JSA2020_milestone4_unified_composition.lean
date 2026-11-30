-- Prove2me | Theorems.hex_22.hex_46.Thm_JSA2020_milestone4_unified_composition
-- name    : JSA2020.milestone4_unified_composition
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-28T10:48:15.469055+00:00
-- url     : https://prove2.me/theorems/2246b920-d31e-5716-9dc8-6d19e2310be0
-- title:
--   Unified 7-automaton projection, $18$-state canonical collapse, and nonblocking property
-- statement:
--   Establishes the structural and supervisory-control properties of the selected seven-automaton synchronous product $\mathcal{M}$ (`publishedSyncModel`) over the $32$-event alphabet $\Sigma_{\mathrm{sync}}$ (a subsystem of JSA’s full $9{,}017$-state model in JSA §4.2 / Table 4):
--
--   1. **Seven-component run factorization:** For every finite word $w \in \Sigma_{\mathrm{sync}}^*$ and product state $q = (q_1, \dots, q_7) \in Q_{\mathcal{M}}$, $\hat{\delta}_{\mathcal{M}}(w) = q$ iff each filtered projection $\Pi_{\pi_j}(w)$ drives the $j$-th component (`g06`, `s17`, `s02`, `s07`, `s08`, `s12`, `s22`) to $q_j$.
--   2. **Exact run correspondence with $\mathcal{C}$:** For every $w \in \Sigma_{\mathrm{sync}}^*$,
--
--   $$\hat{\delta}_{\mathcal{M}}(w) = \bigl(\hat{\delta}_{\mathcal{C}}(w)\bigr).\mathrm{map}(\iota).$$
--
--   3. **Exact $18/648$ reachable state space:** A product state $q \in Q_{\mathcal{M}}$ is reachable iff $q = \iota(s)$ for some $s \in Q_{\mathrm{core}}$, and $\iota : Q_{\mathrm{core}} \to Q_{\mathcal{M}}$ is injective.
--   4. **Trimness and nonblocking:** The $18$-state canonical model $\mathcal{C}$ is trim (accessible and co-accessible), and the $648$-state subsystem product $\mathcal{M}$ is Ramadge–Wonham nonblocking (co-accessible).
--
--   This reduces trace verification and deadlock analysis on the $648$-state seven-automaton subsystem product to the compact $18$-state canonical generator.
-- source:
--   D. B. de Oliveira, R. S. de Oliveira, and T. Cucinotta, JSA 107 (2020), §§3–4, Figs. 17–19, 21–22, 33–34. https://retis.santannapisa.it/~tommaso/publications/Elsevier-JSA-2020.pdf#page=23 · https://github.com/kmehltretter82/linux-rv-lean/blob/5dc862ba2db754886673b00feb1d76c0ed41ae7b/LinuxRV/ThreadSync.lean#L604-L618

import Definitions.hex_0a.hex_b4.Def_JSA2020_SyncModel
open RamadgeWonham.Shared CassandrasLafortune

namespace JSA2020
theorem milestone4_unified_composition :
    (∀ (w : List SyncEvent) (q : SyncModelState),
      publishedSyncModel.run w = some q ↔
        g06.run (w.filterMap g06View) = some q.1 ∧
        s17.run (w.filterMap s17View) = some q.2.1 ∧
        s02.run (w.filterMap s02View) = some q.2.2.1 ∧
        s07.run (w.filterMap s07View) = some q.2.2.2.1 ∧
        s08.run (w.filterMap s08View) = some q.2.2.2.2.1 ∧
        s12.run (w.filterMap s12View) = some q.2.2.2.2.2.1 ∧
        s22.run (w.filterMap s22View) = some q.2.2.2.2.2.2) ∧
    (∀ w : List SyncEvent,
      publishedSyncModel.run w = (canonicalSyncModel.run w).map embedCore) ∧
    (∀ q : SyncModelState,
      (∃ w : List SyncEvent, publishedSyncModel.run w = some q) ↔
        ∃ s : CoreState, q = embedCore s) ∧
    Function.Injective embedCore ∧
    canonicalSyncModel.IsTrim ∧
    publishedSyncModel.CoAccessible := by sorry
end JSA2020
