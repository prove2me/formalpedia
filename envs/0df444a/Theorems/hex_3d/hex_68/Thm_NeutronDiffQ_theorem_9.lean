-- Prove2me | Theorems.hex_3d.hex_68.Thm_NeutronDiffQ_theorem_9
-- name    : NeutronDiffQ.theorem_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:31.459555+00:00
-- url     : https://prove2.me/theorems/3d68a7c0-ee55-5d6b-9797-8a529f84af2e
-- title:
--   Theorem 9 — $F(F^TLF)^+F^T=L^{-1}$ for the BPX preconditioner
-- statement:
--   Let $L$ be the stiffness matrix of Problem 4 for the data of Problem 1 at mesh size $h=2^{-L_v}$ ($L_v\ge1$ levels), and let $F=F^3_{L_v}$ be the modified BPX preconditioner of Definition 12. Then
--   $$F\,(F^TLF)^+\,F^T=L^{-1},$$
--   where $M^+$ is the Moore-Penrose pseudoinverse.
--
--   This identity lets the algorithm invert $L$ through the well-conditioned matrix $F^TLF$.
--
--   Differences from the source:
--   - reading: L of Problem 4 and F the BPX preconditioner of Definition 12 (sizes left implicit) → mesh size h = 2^{-L_v} with L_v ≥ 1 levels and F = F^3_{L_v}; reason: F(Fᵀ L F)⁺ Fᵀ is defined only when F has N = (1/h − 1)^3 = n^3_{L_v} rows, which forces d = 3 and h = 2^{-L_v}; Definition 9 counts grid levels from l = 1 (N^(d)_L = Σ_{l=1}^L n^d_l, h = 2^{-l}); level 0 has no interior node
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Theorem 9, p. 28

import Mathlib
import Definitions.hex_e9.hex_93.Def_NeutronDiffQ_Interp

open scoped Matrix

namespace NeutronDiffQ

/-- **Theorem 9** (arXiv:2604.05098v2, p. 28). Let `L` be the stiffness matrix of Problem 4 at
mesh size `h = 2^{−L_v}` and `F = F^3_{L_v}` the modified BPX preconditioner (Definition 12).
Then `F (Fᵀ L F)⁺ Fᵀ = L⁻¹` (124), where `M⁺` is the Moore-Penrose pseudoinverse. -/
theorem theorem_9 (data : NeutronData) (Lv : ℕ) (hLv : 1 ≤ Lv) :
    bpx 3 Lv * pinv ((bpx 3 Lv)ᵀ * stiffMat data (2 ^ Lv) * bpx 3 Lv) * (bpx 3 Lv)ᵀ =
      (stiffMat data (2 ^ Lv))⁻¹ := by sorry

end NeutronDiffQ
