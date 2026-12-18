-- Prove2me | Theorems.hex_0e.hex_22.Thm_SharpQCap_eq_45
-- name    : SharpQCap.eq_45
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:42.137368+00:00
-- url     : https://prove2.me/theorems/0e222553-bc9e-56b0-a371-2825705ee1e3
-- title:
--   Eq. (45) — $w_{AD}(\mathcal N)$ is the optimum of the semidefinite program (45)
-- statement:
--   For every finite-dimensional channel $\mathcal N:A'\to B$, $w_{AD}(\mathcal N)$ is the optimum of the program: maximize $w$ over $w\in\mathbb R$, $Y_{AB}=Y_{AB}^\dagger$, $X_{ABB'}=X_{ABB'}^\dagger$ subject to $0\le w\le1$, $0\le Y_{AB}\le J_{\mathcal N}$, $\mathrm{Tr}_BY_{AB}=wI_A$, $X_{ABB'}\ge0$, $\mathrm{Tr}_{B'}X_{ABB'}=Y_{AB}$, $F_{BB'}X_{ABB'}F_{BB'}=X_{ABB'}$: $w_{AD}(\mathcal N)$ is feasible and every feasible $w$ is at most $w_{AD}(\mathcal N)$.
--
--   Differences from the source:
--   - reading: w_AD(N) is the optimum over w, Y, X of (45) → IsGreatest (feasible values of (45)) (w_AD N); reason: 'is the optimum' means the maximum is attained and equals w_AD
--   - encoding: Y_AB = Y_AB†, X_ABB′ = X_ABB′† and 0 ≤ Y, X ≥ 0 → PosSemidef Y, PosSemidef X (which include Hermiticity); reason: same feasible set
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Eq. (45) (SDP for the antidegradable weight), p. 7

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_91.hex_87.Def_SharpQCap_AntidegradableWeight

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Eq. (45), p. 7:
"Because antidegradability is equivalent to the existence of a symmetric two-output extension,
Eq. (41) is a semidefinite program. … With `B′ ≃ B` and `F_{BB′}` the swap, `w_AD(N)` is the optimum
over `w ∈ ℝ`, `Y_{AB} = Y_{AB}†`, and `X_{ABB′} = X_{ABB′}†` of: maximize `w` subject to
`0 ≤ w ≤ 1`, `0 ≤ Y_{AB} ≤ J_N`, `Tr_B Y_{AB} = w I_A`, `X_{ABB′} ≥ 0`, `Tr_{B′} X_{ABB′} = Y_{AB}`,
`F_{BB′} X_{ABB′} F_{BB′} = X_{ABB′}` (45)."
-/

namespace SharpQCap

open WildeQIT

/-- **Eq. (45)**: `w_AD(N)` is the optimum of the SDP (45): it is feasible and every feasible `w`
is at most `w_AD(N)`. -/
theorem eq_45 {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
    (N : QChannel A' B) : IsGreatest (sdpSet N) (wAD N) := by sorry

end SharpQCap
