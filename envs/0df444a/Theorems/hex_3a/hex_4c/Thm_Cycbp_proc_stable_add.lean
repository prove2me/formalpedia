-- Prove2me | Theorems.hex_3a.hex_4c.Thm_Cycbp_proc_stable_add
-- name    : Cycbp.proc_stable_add
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:29:34.66984+00:00
-- url     : https://prove2.me/theorems/3a4cfe5c-ea42-5a35-8336-d6f3a71d0aa7
-- title:
--   C$_k$ bootstrap: stability at round $i$ persists to all later rounds
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **Stability is permanent.** For the $C_k$-bootstrap process $\mathrm{proc}\ k\ G\ i$ (the graph after $i$ rounds, $(step\ k)^i G$), stability at round $i$ means $\mathrm{proc}\ k\ G\ i=\mathrm{proc}\ k\ G\ (i+1)$, i.e. one more round adds nothing.
--
--   This variation asserts permanence: for every $t$,
--
--   $$\mathrm{proc}\ k\ G\ (i+t)=\mathrm{proc}\ k\ G\ i.$$
--
--   If true, the running time $\mathrm{runTime}\ k\ G$ (the least stable round) indeed names the final graph, and every later round can be replaced by the stable graph in downstream arguments. A disproof would exhibit $k,G,i,t$ above where round $i+t$ differs from round $i$, again a finite check on a fixed finite graph.
--
--   **Formalization Note.** `proc` and `step` are those of `Definitions.Def_Cycbp_Basic`, for a graph on an arbitrary vertex type.
--
--   **Why this is a variation.** Why this is a variation. The December 2026 wave proved the process's functoriality (`step_map`, `proc_le_proc`); this poses the stability-permanence principle those results presuppose when `runTime` is used as the final round.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Variation on the Cycbp process definitions, Definitions.Def_Cycbp_Basic (companion to Cycbp.step_map, Cycbp.proc_le_proc, Proved Dec 2026). Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

/-- Once the `C_k`-bootstrap process is stable at round `i`, it stays at the
same graph for every later round. -/
theorem proc_stable_add {V : Type*} {k : ℕ} {G : SimpleGraph V} {i : ℕ}
    (h : proc k G i = proc k G (i + 1)) (t : ℕ) : proc k G (i + t) = proc k G i := by sorry

end Cycbp
