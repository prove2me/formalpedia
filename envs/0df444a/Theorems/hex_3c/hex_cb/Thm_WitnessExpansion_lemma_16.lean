-- Prove2me | Theorems.hex_3c.hex_cb.Thm_WitnessExpansion_lemma_16
-- name    : WitnessExpansion.lemma_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:54.032257+00:00
-- url     : https://prove2.me/theorems/3ccb4a06-254e-521b-b269-2e1bbcf3f024
-- title:
--   Lemma 16 — the central sector difference as $\sum_p\beta_{n,p}S_{n-4p}$
-- statement:
--   For $n\ge4$ and every fixed-parity pure state $\psi$: $B_{\lfloor n/2\rfloor}(\psi)-\binom n{\lfloor n/2\rfloor}=\sum_{p=1}^{\lfloor n/4\rfloor}\beta_{n,p}S_{n-4p}(\psi)$ (F139).
--
--   Differences from the source:
--   - reading: n-qubit fermionic system → n ≥ 4; reason: standing assumption of Section VII B (p. 13): ‘we assume n ≥ 4 in the following text’, used for Sections VII B-C and Appendix F 2-3
--   - encoding: Majorana indices 1, …, 2n; n modes as n qubits → Fin (2n) (0-based) with the published FermiCap.Gaussian.majorana; basis Fin n → Fin 2; reason: index shift and relabelling
--   - encoding: fixed-parity pure state ψ → IsFixedParityPure n ψ: ψ = |ψ⟩⟨ψ| for a unit vector and ψ Z^{⊗n} = Z^{⊗n} ψ; reason: same objects (p. 14, (F104))
-- source:
--   arXiv:2606.27105v1, Lemma 16, p. 70

import Mathlib
import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian


/-- **Lemma 16** (rewrite of the central Majorana sector purity difference), arXiv:2606.27105v1,
p. 70. For `n ≥ 4` and every fixed-parity pure state `ψ`,
`B_{⌊n/2⌋}(ψ) − C(n,⌊n/2⌋) = Σ_{p=1}^{⌊n/4⌋} β_{n,p} S_{n−4p}(ψ)` (F139). -/
theorem lemma_16 (n : ℕ) (hn : 4 ≤ n) (ψ : Op n) (hψ : IsFixedParityPure n ψ) :
    sectorPurity n (n / 2) ψ - (n.choose (n / 2) : ℝ) =
      ∑ p ∈ Finset.Icc 1 (n / 4), (beta n p : ℝ) * sFun n (n - 4 * p) ψ := by sorry

end WitnessExpansion
