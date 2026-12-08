-- Prove2me | Theorems.hex_3d.hex_34.Thm_BNSNoisyChannel_capacity_composition
-- name    : BNSNoisyChannel.capacity_composition
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:52.216329+00:00
-- url     : https://prove2.me/theorems/3d34fdcb-2e37-514c-aca9-5c8ae49c8da0
-- title:
--   Eqs. (9.21)–(9.22) — $C(\mathcal N_1)\ge C(\mathcal N_2\circ\mathcal N_1)$ and $C(\mathcal N_2)\ge C(\mathcal N_2\circ\mathcal N_1)$
-- statement:
--   Let $\mathcal N_1$ (from $\mathbb C^c$ to $\mathbb C^m$) and $\mathcal N_2$ (from $\mathbb C^m$ to $\mathbb C^o$) be trace-preserving channels and $\mathbb C^s$ a finite-dimensional source space. The general-encoding limits $C(\mathcal N_1)$, $C(\mathcal N_2)$, $C(\mathcal N_2\circ\mathcal N_1)$ exist and
--   $$C(\mathcal N_1)\ge C(\mathcal N_2\circ\mathcal N_1),\qquad C(\mathcal N_2)\ge C(\mathcal N_2\circ\mathcal N_1).$$
--
--   Differences from the source:
--   - generalization: N1, N2 both on H_c → N1 from C^c to C^m and N2 from C^m to C^o; reason: the paper's results hold for different input and output spaces (p. 14); c = m = o is the paper's case
--   - reading: C_n maximizes over 'all inputs rho to the encoding operation' (9.11) → rho ranges over density operators on the source space H_s^{tensor n}, H_s arbitrary; reason: the encodings of an n-code map H_s^{tensor n} to H_c^{tensor n} (Sec. VIII A, p. 14); the paper usually takes H_s = H_c, which is a special case
--   - encoding: max over the inputs (and encodings) → sSup of the set of attained values; reason: the set is nonempty and bounded above by n log2 dim, and the paper's max is attained (compact set, p. 24), so sSup is the same number
--   - encoding: C = lim_n C_n/n → the bound is the limsup of C_n/n and the statement concludes that C_n/n converges to it; reason: a convergent sequence has its limsup as limit; no default value of a divergent limit enters the statement
--   - encoding: Hilbert spaces (standing assumption: finite-dimensional, nonzero) → finite types s, c with [Nonempty s] [Nonempty c]; reason: the paper's discrete channels have nonzero finite dimension (p. 3)
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Eqs. (9.21)-(9.22): C(N1) ≥ C(N2∘N1) and C(N2) ≥ C(N2∘N1) (Sec. IX B), p. 17

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_66.hex_8c.Def_BNSNoisyChannel_Capacity

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. IX B, Eqs. (9.21)–(9.22), p. 17: for trace-preserving channels `N₁` (from `ℂ^c` to `ℂ^m`)
and `N₂` (from `ℂ^m` to `ℂ^o`) and every finite-dimensional source space `ℂ^s`, the general-encoding
limits `C(N₁)`, `C(N₂)`, `C(N₂ ∘ N₁)` exist and `C(N₁) ≥ C(N₂ ∘ N₁)`, `C(N₂) ≥ C(N₂ ∘ N₁)`. -/
theorem capacity_composition {s c m o : Type} [Fintype s] [DecidableEq s] [Fintype c]
    [DecidableEq c] [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o] [Nonempty s]
    [Nonempty c] (N₁ : Op c m) (N₂ : Op m o) (h₁ : IsChannel N₁) (h₂ : IsChannel N₂) :
    Tendsto (fun n : ℕ => capGeneralN s N₁ n / n) atTop (𝓝 (capGeneral s N₁)) ∧
    Tendsto (fun n : ℕ => capGeneralN s N₂ n / n) atTop (𝓝 (capGeneral s N₂)) ∧
    Tendsto (fun n : ℕ => capGeneralN s (N₂ ∘ N₁) n / n) atTop (𝓝 (capGeneral s (N₂ ∘ N₁))) ∧
    capGeneral s (N₂ ∘ N₁) ≤ capGeneral s N₁ ∧ capGeneral s (N₂ ∘ N₁) ≤ capGeneral s N₂ := by sorry

end BNSNoisyChannel
