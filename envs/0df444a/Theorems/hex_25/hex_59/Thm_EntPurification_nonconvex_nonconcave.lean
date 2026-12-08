-- Prove2me | Theorems.hex_25.hex_59.Thm_EntPurification_nonconvex_nonconcave
-- name    : EntPurification.nonconvex_nonconcave
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:00.881869+00:00
-- url     : https://prove2.me/theorems/25595739-680f-5bcd-ab5c-65fbe25b5808
-- title:
--   Sec. II: $E_p$ is neither convex nor concave (the paper's two witnesses)
-- statement:
--   On two qubits: (a) $E_p(|00\rangle\langle00|)=E_p(|11\rangle\langle11|)=0$ but $E_p(\tfrac12|00\rangle\langle00|+\tfrac12|11\rangle\langle11|)>0$; (b) the completely mixed state $\tfrac14 I$ has $E_p=0$, it equals $\sum_{i=0}^3\tfrac14|\Psi_i\rangle\langle\Psi_i|$, and each Bell state has $E_p(|\Psi_i\rangle\langle\Psi_i|)=1$.
--
--   Differences from the source:
--   - encoding: the four Bell states (unordered) → bell i = (1 ⊗ σᵢ)|Ψ₀⟩ with σ₀..σ₃ = 1, X, Y, Z; reason: clause (b) is symmetric in the four Bell states
--   - encoding: Ep(ρ) = min over purifications ψ ∈ H_{AA′} ⊗ H_{BB′} of E(ψ) (Eq. (4)) → Ep ρ = sInf over all a, b : ℕ and unit vectors ψ on (A × Fin a) × (B × Fin b) with Tr_{A′B′}|ψ⟩⟨ψ| = ρ of S(Tr_{AA′}|ψ⟩⟨ψ|); reason: every finite purifying system is Fin a up to relabelling, which does not change the entropy; attainment of the minimum is the separate Lemma 1; the set is nonempty for a density matrix and bounded below by 0
--   - encoding: log, S, H, η (base unspecified; bits by the paper's normalization: an EPR pair has Ep = 1) → Real.logb 2, published vnEntropy and binaryEntropy in bits; reason: the paper's values (Ep = 1 on Bell states, Ic = k for k EPR pairs, C₁ = 1 − H) fix base 2
-- source:
--   arXiv:quant-ph/0202044v3, Sec. II (Ep is neither convex nor concave), p. 3

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Sec. II, p. 3.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Sec. II, p. 3: `Ep` is neither convex nor concave.** On two qubits:
(a) `|00⟩` and `|11⟩` have `Ep = 0`, but their equal mixture has `Ep > 0`;
(b) the completely mixed state `1/4` has `Ep = 0`, yet it is the equal mixture of the four Bell
states, each of which has `Ep = 1`. -/
theorem nonconvex_nonconcave :
    (Ep (proj (ket2 0 0)) = 0 ∧ Ep (proj (ket2 1 1)) = 0 ∧
      0 < Ep ((1 / 2 : ℂ) • proj (ket2 0 0) + (1 / 2 : ℂ) • proj (ket2 1 1))) ∧
    (Ep ((1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) = 0 ∧
      (1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
        ∑ i, (1 / 4 : ℂ) • proj (bell i) ∧
      ∀ i, Ep (proj (bell i)) = 1) := by sorry

end EntPurification
