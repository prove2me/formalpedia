-- Prove2me | Theorems.hex_04.hex_e7.Thm_WernerNondistill_corollary_4_3
-- name    : WernerNondistill.corollary_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:23.956993+00:00
-- url     : https://prove2.me/theorems/04e7b1df-a031-5b9e-badc-12a5140aecf1
-- title:
--   Corollary 4.3 — $\|P_{aa}\|_{S(2)}=\frac12$ for $\dim U,\dim V\ge2$
-- statement:
--   Assume $\dim U,\dim V\ge2$ (possibly unequal). Then
--   $$\|P_{aa}\|_{S(2)}=\sup_{\|\psi\|=1,\ \mathrm{SR}_{H:H}(\psi)\le2}\langle\psi,P_{aa}\psi\rangle=\tfrac12 .$$
--
--   Differences from the source:
--   - encoding: sup in (47) → IsLUB of the value set; Schmidt rank = rank of the coefficient matrix (13); reason: Lean convention; same value, no default value of sSup
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Corollary 4.3, p. 9

import Mathlib
import Definitions.hex_c2.hex_fe.Def_WernerNondistill_DoubleSkew

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Corollary 4.3, p. 9: "(Sharp antisymmetric-projection norm). Assume `dim U, dim V ≥ 2`. For
`P_aa` in Equation (33), `‖P_aa‖_S(2) = 1/2` (48)."

`‖Q‖_S(2) = sup_{‖ψ‖=1, SR_{H:H}(ψ)≤2} ⟨ψ, Qψ⟩` (47) is stated as the least upper bound of the value set.
-/

open Matrix

namespace WernerNondistill

/-- **Corollary 4.3.** If `dim U, dim V ≥ 2`, then `‖P_aa‖_S(2) = 1/2`: `1/2` is the least upper
bound of `⟨ψ, P_aa ψ⟩` over unit `ψ ∈ H ⊗ H` (`H = U ⊗ V`) of Schmidt rank at most two. -/
theorem corollary_4_3 {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (hU : 2 ≤ Fintype.card U) (hV : 2 ≤ Fintype.card V) :
    IsLUB (sr2Values (Paa U V)) (1 / 2) := by sorry

end WernerNondistill
