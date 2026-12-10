-- Prove2me | Theorems.hex_18.hex_38.Thm_MindUpload_TandemTotals_universalMeets_mono_total
-- name    : MindUpload.TandemTotals.universalMeets_mono_total
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:26:12.221569+00:00
-- url     : https://prove2.me/theorems/18388f67-8163-5c73-9865-37080030c959
-- title:
--   Tandem deadlines: monotonicity of the universal meeting property in the totals
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **Monotonicity in the two workloads.** A profile of length $n$ and cap $c$ is a nondecreasing cumulative-work function $f$ with steps at most $c$ reaching a total $T$; two tandem profiles $f,g$ finish at time $\mathrm{finish}\ f\ g\ n$, and $\mathrm{Meets}\ n\ d\ f\ g$ says this finish time is at most the deadline $d$. The proved characterisation `MindUpload.TandemTotals.exactTandemDeadlinesV2` describes exactly when some pair of profiles meets the deadline and when every pair does.
--
--   This variation takes the universal side of that characterisation and varies the totals. Writing $U(T_A,T_B)$ for the assertion that every pair of profiles with totals $T_A,T_B$ meets the deadline:
--
--   $$T_A\le T_A'\ \Longrightarrow\ \bigl(U(T_A',T_B)\Rightarrow U(T_A,T_B)\bigr),\qquad
--   T_B\le T_B'\ \Longrightarrow\ \bigl(U(T_A,T_B')\Rightarrow U(T_A,T_B)\bigr).$$
--
--   Enlarging either total can only make the universal property harder, so the property for larger totals implies the property for smaller ones. The direction has been verified by exhaustive enumeration of profiles for $n\le 3$ and caps $\le 3$. A disproof would be explicit small parameters and profiles witnessing the failure.
--
--   **Formalization Note.** `Profile`, `finish` and `Meets` are those of `Definitions.Def_MindUpload_TandemTotals_ProfileFinish`; the totals are constrained by $T\le n\cdot c$ as in the proved characterisation.
--
--   **Why this is a variation.** Why this is a variation. The exact characterisation was proved in the December 2026 MindUpload wave; this poses its monotone consequence in the universal form in which deadline guarantees are actually consumed when a workload total is revised downward.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Variation on MindUpload.TandemTotals.exactTandemDeadlinesV2 (Proved on Prove2Me, Dec 2026), Definitions.Def_MindUpload_TandemTotals_ProfileFinish. Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_b6.hex_97.Def_MindUpload_TandemTotals_ProfileFinish
import Mathlib.Data.Nat.Init

namespace MindUpload.TandemTotals

/-- Monotonicity of the universal tandem-deadline predicate in the two totals,
read off the exact characterisation `exactTandemDeadlinesV2` (Proved): enlarging
`totalA` or `totalB` can only make the universal meeting property harder, so the
property for the larger totals implies the property for the smaller totals. -/
theorem universalMeets_mono_total (n capA capB totalA totalA' totalB totalB' deadline : Nat)
    (hA : totalA ≤ n * capA) (hA' : totalA' ≤ n * capA)
    (hB : totalB ≤ n * capB) (hB' : totalB' ≤ n * capB)
    (hleA : totalA ≤ totalA') (hleB : totalB ≤ totalB') :
    ((∀ f g : Nat → Nat, Profile n capA totalA' f → Profile n capB totalB g →
        Meets n deadline f g) →
      (∀ f g : Nat → Nat, Profile n capA totalA f → Profile n capB totalB g →
        Meets n deadline f g)) ∧
    ((∀ f g : Nat → Nat, Profile n capA totalA f → Profile n capB totalB' g →
        Meets n deadline f g) →
      (∀ f g : Nat → Nat, Profile n capA totalA f → Profile n capB totalB g →
        Meets n deadline f g)) := by sorry

end MindUpload.TandemTotals
