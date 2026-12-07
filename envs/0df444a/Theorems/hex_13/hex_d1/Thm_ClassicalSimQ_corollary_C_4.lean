-- Prove2me | Theorems.hex_13.hex_d1.Thm_ClassicalSimQ_corollary_C_4
-- name    : ClassicalSimQ.corollary_C_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:36.375589+00:00
-- url     : https://prove2.me/theorems/13d1feb6-3463-58a2-a1c0-be31b07877b6
-- title:
--   Corollary C.4 — the same for $|\Phi_d\rangle$, every $d\ge4$
-- statement:
--   For every $d\ge4$, the maximally entangled state $|\Phi_d\rangle$ does not admit an exact classical simulation (Definition A.3, all finite-outcome local POVMs on both sides) with any finite message dimension $d_C$.
--
--   This is the Bell-scenario counterpart of $C_{\mathrm{cl}}(d)=\infty$ for $d\ge4$.
--
--   Differences from the source:
--   - encoding: $|\Phi_d\rangle=d^{-1/2}\sum_j|j\rangle\otimes|j\rangle$ acting on $\mathbb C^d\otimes\mathbb C^d$ → its projector `ObliviousRSP.maxEnt (Fin d)` on `Fin d × Fin d`, Kronecker ordering; reason: the density matrix $|\Phi_d\rangle\langle\Phi_d|$ in the product basis; same object
--   - encoding: shared randomness on an arbitrary probability space $(\Lambda,\Sigma_\Lambda,\mu)$ → $\Lambda$ a type in an arbitrary universe $u$ with a σ-algebra and a probability measure; reason: every probability space has a carrier type; the statement holds in every universe
--   - encoding: outcome and message sets $[n]=\{1,\dots,n\}$, $[d_C]$ → `Fin n`, `Fin dC` (0-based); reason: relabelling; same instances
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, Corollary C.4, p. 36

import Mathlib
import Definitions.hex_11.hex_b7.Def_ClassicalSimQ_BellSim
import Definitions.hex_12.hex_23.Def_ObliviousRSP_maxEnt

namespace ClassicalSimQ

universe u

/-- **Corollary C.4** (higher-dimensional maximally entangled states; de Gois, Santos and Vieira,
arXiv:2609.04182v1, p. 36). For every `d ≥ 4`, the maximally entangled state `|Φ_d⟩` does not
admit an exact classical simulation (Definition A.3) with any finite message dimension. -/
theorem corollary_C_4 (d : ℕ) (hd : 4 ≤ d) (dC : ℕ) :
    ¬ SimBell.{u} d d dC (ObliviousRSP.maxEnt (Fin d)) := by sorry

end ClassicalSimQ
