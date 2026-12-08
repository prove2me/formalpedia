-- Prove2me | Theorems.hex_3b.hex_72.Thm_CoupledLayerCodes_xcube_logical_count
-- name    : CoupledLayerCodes.xcube_logical_count
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:42:40.110165+00:00
-- url     : https://prove2.me/theorems/3b720d6f-c20a-5311-8079-24f7fa6b4464
-- title:
--   The X-cube data satisfy assumptions 1, 2 and give $2(L_x+L_y+L_z)-3$ logical qubits
-- statement:
--   For the condensation data of the X-cube (Sec. III C) on the periodic $L_x\times L_y\times L_z$ lattice ($L_x,L_y,L_z\ge2$): assumptions 1 and 2 hold; $\dim\mathrm{Ker}\,\epsilon_x'^T=L_x+L_y-1$, $\dim A_2=L_z$, $\dim\mathrm{Im}\,\delta_2^T=L_z-1$, hence (A1) has dimension $L_x+L_y-1$; $\dim\mathrm{Ker}\,d_1^T=L_x+L_y$, $\dim Q_2=L_z$, $\dim\epsilon_x(\mathrm{Ker}\,\epsilon'_x)=L_x+L_y-2$, $\dim\mathrm{Im}\,\delta_2=L_z-1$, hence (A2) has dimension $L_x+L_y+2(L_z-1)$; in total the X-cube code has $\dim(\mathrm{A1})+\dim(\mathrm{A2})=2(L_x+L_y+L_z)-3$ logical qubits.
--
--   Differences from the source:
--   - reading: "Assuming periodic boundary condition", lattice sizes unrestricted → L_x, L_y, L_z ≥ 2; reason: excluded: a direction of length 1, where edges are loops (the same reading as the X-cube milestone)
--   - reading: "Ker ε′ᵀ_x = L_x + L_y − 1, A₂ = L_z, …" (spaces written for their dimensions) and "the dimension of (A1) ⊕ (A2) gives 2(L_x+L_y+L_z) − 3" → each stated dimension, and k = n − rank H_X − rank H_Z = 2(L_x + L_y + L_z) − 3; reason: by the classical-case count the dimension of (A1) ⊕ (A2) is the number of logical qubits
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, X-cube logical count (Appendix A.1), p. 31

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_39.hex_2d.Def_CoupledLayerCodes_Counts
import Definitions.hex_ca.hex_3b.Def_CoupledLayerCodes_CoupledLayer
import Definitions.hex_69.hex_98.Def_CoupledLayerCodes_XCube

namespace CoupledLayerCodes

/-- **X-cube logical count** (arXiv:2608.10069v1, Appendix A.1, p. 31), periodic boundary
conditions, `L_x, L_y, L_z ≥ 2`. The condensation data of the X-cube (Sec. III C) satisfy
assumptions 1 and 2; `dim Ker ε'ᵀ_x = L_x + L_y − 1`, `dim A₂ = L_z`, `dim Im δ₂ᵀ = L_z − 1`, so (A1)
has dimension `L_x + L_y − 1`; `dim Ker d₁ᵀ = L_x + L_y`, `dim Q₂ = L_z`,
`dim ε_x(Ker ε'_x) = L_x + L_y − 2`, `dim Im δ₂ = L_z − 1`, so (A2) has dimension
`L_x + L_y + 2(L_z − 1)`; in total the code has `2(L_x + L_y + L_z) − 3` logical qubits. -/
theorem xcube_logical_count (Lx Ly Lz : ℕ) [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hx : 2 ≤ Lx) (hy : 2 ≤ Ly) (hz : 2 ≤ Lz) :
    (XCube.data Lx Ly Lz).Assumption1 ∧ (XCube.data Lx Ly Lz).Assumption2 ∧
    CSSCLData.dimZ (perp (XCube.cone4 Lx Ly).ε') = (Lx : ℤ) + Ly - 1 ∧
    (Fintype.card (ZMod Lz) : ℤ) = Lz ∧
    CSSCLData.dimZ (LinearMap.range (lin (XCube.repX Lz).δT)) = (Lz : ℤ) - 1 ∧
    (XCube.data Lx Ly Lz).dimA1 = (Lx : ℤ) + Ly - 1 ∧
    CSSCLData.dimZ (perp (XCube.isingCSS Lx Ly).d) = (Lx : ℤ) + Ly ∧
    CSSCLData.dimZ (XCube.data Lx Ly Lz).epsXKer = (Lx : ℤ) + Ly - 2 ∧
    CSSCLData.dimZ (LinearMap.range (lin (XCube.repX Lz).δ)) = (Lz : ℤ) - 1 ∧
    (XCube.data Lx Ly Lz).dimA2 = (Lx : ℤ) + Ly + 2 * ((Lz : ℤ) - 1) ∧
    (XCube.data Lx Ly Lz).numLogical = 2 * ((Lx : ℤ) + Ly + Lz) - 3 := by sorry

end CoupledLayerCodes
