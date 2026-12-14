-- Prove2me | Theorems.hex_33.hex_30.Thm_CoupledLayerCodes_eq_B1
-- name    : CoupledLayerCodes.eq_B1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:44.099031+00:00
-- url     : https://prove2.me/theorems/33300c6f-863e-5255-b1a5-0c5321d5ebe3
-- title:
--   Eq. (B1): the symplectic double of the e − m quotient is the quotient of the double, $\omega(S/G)=\omega(S)/G$
-- statement:
--   For a stabilizer code with an e − m symmetry by $G$ (free right action, $U_g=h^{\gamma(g)}$) and qubit representatives $q=\tilde q\cdot g_q$, the induced representatives of the doubled qubits are $q(a)=\tilde q(a+\gamma(g_q))\cdot g_q$, and the diagram (B1) commutes: for every stabilizer $\tilde s$,
--   $$\omega_X(\tilde s_G)=\omega_X(\tilde s)_G,\qquad\omega_Z(\tilde s_G)=\omega_Z(\tilde s)_G,$$
--   where on the right the quotient is by the induced pure-permutation action. Hence $\omega(S/G)=\omega(S)/G$.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - reading: "ω(S/G) = ω(S)/G" and the commuting diagram (B1) → generator-wise equalities ω_X(s̃_G) = ω_X(s̃)_G and ω_Z(s̃_G) = ω_Z(s̃)_G for every operator s̃, with the induced representatives; reason: this is the computation on p. 34; equal generators give equal codes
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Eq. (B1), p. 34

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells

namespace CoupledLayerCodes

/-- **Eq. (B1)** (arXiv:2608.10069v1, Appendix B.1, p. 34).
For a stabilizer code with an e − m symmetry by `G` (free right action, `U_g = h^{γ(g)}`) and qubit
representatives `q = q̃ · g_q`, the diagram (B1) commutes: the symplectic double of the e − m
quotient equals the quotient of the symplectic double by the induced pure permutation, with qubit
representatives `q̃(0), q̃(1)`, i.e. `ω_X(s̃_G) = ω_X(s̃)_G` and `ω_Z(s̃_G) = ω_Z(s̃)_G` for every
stabilizer `s̃`, so `ω(S/G) = ω(S)/G`. -/
theorem eq_B1 {G Q : Type*} [Group G] (act : Q → G → Q) (γ : G →* Multiplicative (ZMod 2))
    (rep : Q → Q) (elt : Q → G) (hact : IsRightAction act) (hfree : IsFreeRight act)
    (hsec : IsRightSection act rep elt) :
    IsRightSection (dblAct act γ) (dblRep rep elt γ) (fun p => elt p.1) ∧
    ∀ P : Pauli Q,
      omegaX (quotOp (emCliff γ) rep elt P) =
        quotOp (idCliff (G := G)) (dblRep rep elt γ) (fun p => elt p.1) (omegaX P) ∧
      omegaZ (quotOp (emCliff γ) rep elt P) =
        quotOp (idCliff (G := G)) (dblRep rep elt γ) (fun p => elt p.1) (omegaZ P) := by sorry

end CoupledLayerCodes
