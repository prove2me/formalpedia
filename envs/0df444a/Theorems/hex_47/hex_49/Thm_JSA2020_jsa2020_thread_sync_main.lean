-- Prove2me | Theorems.hex_47.hex_49.Thm_JSA2020_jsa2020_thread_sync_main
-- name    : JSA2020.jsa2020_thread_sync_main
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-28T10:49:04.35627+00:00
-- url     : https://prove2.me/theorems/4749bf62-0b5e-5d7b-825d-8a9eb9e7e9ce
-- title:
--   Nonblocking 7-automaton thread synchronization, control laws, and SEFM table-monitor correctness
-- statement:
--   Establishes the main supervisory-control, synchronization-law, and runtime-verification theorem for the selected seven-automaton PREEMPT_RT thread-synchronization subsystem $\mathcal{M}$ (`publishedSyncModel`, combining `G06`, `S02`, `S17`, `S07`, `S08`, `S12`, `S22`) over the $32$-event alphabet $\Sigma_{\mathrm{sync}}$ (a subsystem of JSA’s full $9{,}017$-state model; omitting e.g. `S03` lets $\mathcal{M}$ accept `schedule_entry` from its initial state):
--
--   1. **Supervisory nonblocking and canonical collapse (for the seven-automaton subsystem):** $\mathcal{M}$ is Ramadge–Wonham nonblocking (`CoAccessible`), the $18$-state canonical model $\mathcal{C}$ is trim (`IsTrim`), and for every finite trace $w \in \Sigma_{\mathrm{sync}}^*$, $\hat{\delta}_{\mathcal{M}}(w) = (\hat{\delta}_{\mathcal{C}}(w)).\mathrm{map}(\iota)$.
--   2. **Unified synchronization laws:** For every legal prefix $w$ reaching $\iota(p, i, c)$ in $\mathcal{M}$,
--
--   $$\begin{aligned}
--   w \cdot \mathsf{notify}(a) \in L(\mathcal{M}) &\iff p \neq \mathsf{enabled} \land i \neq \mathsf{noIRQ}, \\
--   w \cdot \mathsf{switch}(k) \in L(\mathcal{M}) &\iff p = \mathsf{scheduling} \land i = \mathsf{masked} \land c = \mathsf{scheduler}, \\
--   w \cdot \mathsf{lock}(k, a) \in L(\mathcal{M}) &\iff i = \mathsf{noIRQ},
--   \end{aligned}$$
--
--   together with exact hardware-IRQ exclusion for `scheduleEntry` ($c = \mathsf{thread} \land i \neq \mathsf{handling}$), `scheduleExit` ($c = \mathsf{scheduler} \land i \neq \mathsf{handling}$), `enableSched` ($p = \mathsf{scheduling} \land i \neq \mathsf{handling}$), and both task-state updates ($i \neq \mathsf{handling}$).
--   3. **SEFM 2019 table-monitor soundness and first-failure reporting:** For every $w \in \Sigma_{\mathrm{sync}}^*$, `syncMonitor w` returns $\mathrm{ok}(\eta_Q(s))$ iff $\hat{\delta}_{\mathcal{M}}(w) = \iota(s)$, and returns $\mathrm{error}(n, \eta_Q(s), \eta_\Sigma(e))$ (the zero-based index, encoded core state, and encoded event) iff $w = u \cdot [e] \cdot v$ with $|u| = n$, $\hat{\delta}_{\mathcal{M}}(u) = \iota(s)$, and `componentBlocked (embedCore s) e` holds (proving that at least one participating component of $\mathcal{M}$ blocks on $e$ at $\iota(s)$).
-- source:
--   D. B. de Oliveira, R. S. de Oliveira, and T. Cucinotta, ISORC 2019 (Figs. 10–12) & JSA 107 (2020, §§3–5, Figs. 17–19, 21–22, 33–34). https://retis.santannapisa.it/~tommaso/publications/Elsevier-JSA-2020.pdf#page=23 · https://github.com/kmehltretter82/linux-rv-lean/blob/5dc862ba2db754886673b00feb1d76c0ed41ae7b/LinuxRV/ThreadSync.lean#L723-L749

import Definitions.hex_0a.hex_b4.Def_JSA2020_SyncModel
open RamadgeWonham.Shared CassandrasLafortune

namespace JSA2020
theorem jsa2020_thread_sync_main :
    (publishedSyncModel.CoAccessible ∧
      canonicalSyncModel.IsTrim ∧
      ∀ w : List SyncEvent,
        publishedSyncModel.run w = (canonicalSyncModel.run w).map embedCore) ∧
    (∀ (w : List SyncEvent) (p : PreemptState) (i : IRQState) (c : SchedContext),
      publishedSyncModel.run w = some (embedCore (p, i, c)) →
      (∀ a : Notification,
        (w ++ [SyncEvent.notify a] : List SyncEvent) ∈ publishedSyncModel.L ↔
          p ≠ PreemptState.enabled ∧ i ≠ IRQState.noIRQ) ∧
      (∀ k : SwitchEvent,
        (w ++ [SyncEvent.switch k] : List SyncEvent) ∈ publishedSyncModel.L ↔
          p = PreemptState.scheduling ∧ i = IRQState.masked ∧ c = SchedContext.scheduler) ∧
      (∀ (k : LockKind) (a : LockAction),
        (w ++ [SyncEvent.lock k a] : List SyncEvent) ∈ publishedSyncModel.L ↔
          i = IRQState.noIRQ) ∧
      ((w ++ [SyncEvent.scheduler SchedulerEvent.scheduleEntry] : List SyncEvent) ∈
          publishedSyncModel.L ↔
        c = SchedContext.thread ∧ i ≠ IRQState.handling) ∧
      ((w ++ [SyncEvent.scheduler SchedulerEvent.scheduleExit] : List SyncEvent) ∈
          publishedSyncModel.L ↔
        c = SchedContext.scheduler ∧ i ≠ IRQState.handling) ∧
      ((w ++ [SyncEvent.preempt PreemptEvent.enableSched] : List SyncEvent) ∈
          publishedSyncModel.L ↔
        p = PreemptState.scheduling ∧ i ≠ IRQState.handling) ∧
      (∀ t : TaskStateEvent,
        (w ++ [SyncEvent.taskState t] : List SyncEvent) ∈ publishedSyncModel.L ↔
          i ≠ IRQState.handling)) ∧
    (∀ w : List SyncEvent,
      (∀ s : CoreState, syncMonitor w = Except.ok (coreStateEnum s) ↔
        publishedSyncModel.run w = some (embedCore s)) ∧
      (∀ (idx : Nat) (s : CoreState) (e : SyncEvent),
        syncMonitor w = Except.error (idx, coreStateEnum s, syncEventEnum e) ↔
        ∃ pre post : List SyncEvent, w = pre ++ e :: post ∧ pre.length = idx ∧
          publishedSyncModel.run pre = some (embedCore s) ∧
          componentBlocked (embedCore s) e)) := by sorry
end JSA2020
