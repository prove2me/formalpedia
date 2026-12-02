-- Prove2me | Theorems.hex_16.hex_fa.Thm_SandwichedRenyiRelativeEntropy_maxRelEntropyNN_monotone
-- name    : SandwichedRenyiRelativeEntropy.maxRelEntropyNN_monotone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:42:13.076699+00:00
-- url     : https://prove2.me/theorems/16fa94f8-25c4-5a4e-940c-691d1bcc3eab
-- title:
--   Sandwiched Renyi Relative Entropy: max Rel Entropy NN monotone
-- statement:
--   **Data-processing inequality for the max-relative entropy** (`α = ∞`).
--       For any CPTP map `Φ` and non-negative `ρ, σ`, `D_∞(Φ ρ ‖ Φ σ) ≤ D_∞(ρ ‖ σ)`.
--       Proved through the order-theoretic characterization: `maxRelSet ρ σ ⊆ maxRelSet (Eρ)(Eσ)`
--       (positivity of `Φ`), so the infimum decreases and `log` is monotone.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Monotonicity.lean#L384-L424
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Monotonicity.lean#L384-L424

import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_6f.hex_8a.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Monotonicity
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.maxRelEntropyNN_monotone
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    maxRelEntropyNN (Φ.toFun ρ)
      (Φ.toFun σ) ≤ maxRelEntropyNN ρ σ := by sorry
