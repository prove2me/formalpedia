-- Prove2me | Theorems.hex_00.hex_5e.Thm_SharpQCap_eq_41
-- name    : SharpQCap.eq_41
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:55.638513+00:00
-- url     : https://prove2.me/theorems/005ed77f-a88a-51c3-a7c8-bdd44067b5b0
-- title:
--   Eq. (41) — $w=0$ is feasible and the maximum defining $w_{AD}(\mathcal N)$ is attained
-- statement:
--   For every finite-dimensional channel $\mathcal N:A'\to B$, the value $w=0$ is feasible for (41), i.e. $\mathcal N=0\cdot\mathcal A+1\cdot\mathcal S$ with $\mathcal A$ antidegradable and $\mathcal S$ a channel, and the supremum $w_{AD}(\mathcal N)$ of the feasible weights is attained (it is the maximum of (41)).
--
--   Differences from the source:
--   - encoding: w_AD(N) := max of (41) → w_AD(N) := sSup of the feasible set; IsGreatest (feasible set) (w_AD N) stated here; reason: the definition cannot presuppose attainment; this item states it
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Eq. (41) (w = 0 feasible, maximum attained), p. 7

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_91.hex_87.Def_SharpQCap_AntidegradableWeight

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Eq. (41), p. 7:
"`w_AD(N) := max_{w,A,S} w` subject to `N = wA + (1 − w)S`, `0 ≤ w ≤ 1`, `A` antidegradable, `S` a
channel (41). The value `w = 0` is always feasible and the maximum is attained in finite
dimensions."
-/

namespace SharpQCap

open WildeQIT

/-- **Eq. (41)**: `w = 0` is feasible, and the maximum defining `w_AD(N)` is attained. -/
theorem eq_41 {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
    (N : QChannel A' B) : 0 ∈ adWeightSet N ∧ IsGreatest (adWeightSet N) (wAD N) := by sorry

end SharpQCap
