-- Prove2me | Theorems.hex_28.hex_80.Thm_NeutronDiffQ_lemma_8
-- name    : NeutronDiffQ.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:56.556745+00:00
-- url     : https://prove2.me/theorems/288077ba-1813-52c7-a157-59d6979f449e
-- title:
--   Lemma 8 — $\|I^1_{l\to l+1}\|\le\sqrt2$
-- statement:
--   For every level $l\ge1$, the spectral norm of the 1D one-level interpolation operator satisfies
--   $$\|I^1_{l\to l+1}\|\le\sqrt2 .$$
--
--   This bound, raised to the power $d(L-l)$, controls the norm of the BPX preconditioner.
--
--   Differences from the source:
--   - reading: the level l is left implicit → 1 ≤ l; reason: Definition 9 counts grid levels from l = 1 (N^(d)_L = Σ_{l=1}^L n^d_l, h = 2^{-l}); level 0 has no interior node
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Lemma 8, p. 19

import Mathlib
import Definitions.hex_e9.hex_93.Def_NeutronDiffQ_Interp

open scoped Matrix

namespace NeutronDiffQ

/-- **Lemma 8** (arXiv:2604.05098v2, p. 19). The spectral norm of the one-level 1D interpolation
operator satisfies `‖I^1_{l→l+1}‖ ≤ √2`. -/
theorem lemma_8 (l : ℕ) (hl : 1 ≤ l) : specNorm (interp1 l (l + 1)) ≤ Real.sqrt 2 := by sorry

end NeutronDiffQ
