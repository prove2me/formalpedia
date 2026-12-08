-- Prove2me | Theorems.hex_16.hex_0d.Thm_IndistCorr_sec_3_4_M_eq_H
-- name    : IndistCorr.sec_3_4_M_eq_H
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:30.943368+00:00
-- url     : https://prove2.me/theorems/160d3d38-6f1f-5071-8ad6-71fd13d57646
-- title:
--   Section 3.4 (p. 17): the invariance group $M$ of the dualisation is $SO(d)$ in a magic basis and $M=H$, for two qubits, two fermions in $\mathbb C^4$, two bosons in $\mathbb C^2$
-- statement:
--   In each of the three systems (two qubits, $d=4$; two fermions with a four-dimensional single-particle space, $d=6$; two bosons with a two-dimensional single-particle space, $d=3$), let $M$ be the subgroup of $G=SU(d)$ of all $U$ with $\langle\tilde\Phi_1|\Phi_2\rangle=\langle\tilde\Psi_1|\Psi_2\rangle$ whenever $\Phi_i=U\Psi_i$, for all $\Psi_1,\Psi_2$. Then $U\in M$ iff $UDU^\dagger=D$ (40); in every magic basis $M$ consists exactly of the real orthogonal matrices of determinant one, $M=SO(d)$ ((41)); and $M=H$, the local / single-particle group in its $d$-dimensional representation.
--
--   Differences from the source:
--   - encoding: G = SU(d) and H = [SU(2)⊗SU(2), SU(4), SU(2)] "in its d-dimensional representation"; "written in a magic basis" → d×d matrices in the fixed orthonormal bases of Def_IndistCorr_TwoBody; H = {A ⊗ B} resp. the image of U ↦ U⊗U on the antisymmetric / symmetric subspace; a magic basis is a unitary Q with M Q̄ = Q and "U written in Q" is Q†UQ; reason: coordinates in a fixed orthonormal basis; the paper identifies H with this representation (p. 17)
--   - encoding: UDU† = D for the antiunitary D = M_D K → U M_D Uᵀ = M_D; reason: UDU† x = U M_D Uᵀ x̄, so the two conditions coincide
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Section 3.4, p. 17 (PDF 17)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_d3.hex_de.Def_IndistCorr_TwoBody

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Section 3.4, `M = H`** (arXiv:quant-ph/0203060v1, p. 17). In each of the three systems
(two qubits, `d = 4`; two fermions with a four-dimensional single-particle space, `d = 6`; two
bosons with a two-dimensional single-particle space, `d = 3`), the subgroup `M ⊆ G = SU(d)` of
transformations leaving every `⟨Ψ̃₁|Ψ₂⟩` invariant is characterized by `UDU† = D` (40); in every
magic basis it is exactly `SO(d)` (41); and `M = H`. -/
theorem sec_3_4_M_eq_H :
    DualInvarianceIsLocal qubitDualMat qubitLocal ∧
      DualInvarianceIsLocal fermDualMat fermLocal ∧
      DualInvarianceIsLocal bosDualMat bosLocal := by sorry

end IndistCorr
