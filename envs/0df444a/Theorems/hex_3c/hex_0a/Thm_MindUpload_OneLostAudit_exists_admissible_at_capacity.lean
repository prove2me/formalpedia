-- Prove2me | Theorems.hex_3c.hex_0a.Thm_MindUpload_OneLostAudit_exists_admissible_at_capacity
-- name    : MindUpload.OneLostAudit.exists_admissible_at_capacity
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:29:38.029403+00:00
-- url     : https://prove2.me/theorems/3c0a4e15-b7ab-51ab-b872-b5cd089c69e0
-- title:
--   One-lost audit: the capacity bound is attained at every length
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **Sharpness of the one-lost-audit capacity.** An admissible list (for cap $c$) is a list of positive integers below $c$ whose consecutive pairs also sum to at most $c$. The proved theorem `MindUpload.OneLostAudit.oneLostAuditCapacityV2` characterises the attainable sums of admissible lists of length $n$ by $n\le \mathrm{span}\le (n/2)c+(n\bmod 2)(c-1)$.
--
--   This variation poses the attainment of the upper endpoint: for every $c\ge 2$ and every $n$ there is an admissible list of length $n$ with sum exactly $(n/2)c+(n\bmod 2)(c-1)$:
--
--   $$\exists\ g_s,\quad |g_s|=n,\ \sum g_s=(n/2)c+(n\bmod 2)(c-1),\ \mathrm{admissible}\ c\ g_s.$$
--
--   If true, the capacity formula is not merely an upper bound but the exact maximum auditable span, which is what an auditor sizing a span needs. A disproof at some $(c,n)$ is a finite exhaustion over admissible lists of that length and cap.
--
--   **Formalization Note.** `admissible` is that of `Definitions.Def_MindUpload_OneLostAudit_admissible`; lists and sums are the standard ones.
--
--   **Why this is a variation.** Why this is a variation. The characterisation was proved in the December 2026 MindUpload wave; this poses its sharpness endpoint as a standalone existence statement, the first form a consumer of the capacity formula needs.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Sharpness variation on MindUpload.OneLostAudit.oneLostAuditCapacityV2 (Proved on Prove2Me, Dec 2026), Definitions.Def_MindUpload_OneLostAudit_admissible. Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_f5.hex_73.Def_MindUpload_OneLostAudit_admissible
import Mathlib.Data.Nat.Init
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

namespace MindUpload.OneLostAudit

/-- The capacity bound of `oneLostAuditCapacityV2` (Proved) is attained: for
every length `n` there is an admissible list whose sum is exactly
`(n / 2) * cap + (n % 2) * (cap - 1)`. -/
theorem exists_admissible_at_capacity (cap n : ℕ) (hc : 2 ≤ cap) :
    ∃ gs : List ℕ, gs.length = n ∧
      gs.sum = (n / 2) * cap + (n % 2) * (cap - 1) ∧ admissible cap gs := by sorry

end MindUpload.OneLostAudit
