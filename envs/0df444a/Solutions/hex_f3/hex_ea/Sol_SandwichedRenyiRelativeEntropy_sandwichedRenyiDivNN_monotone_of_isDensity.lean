-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN_monotone_of_isDensity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:42:56.434202+00:00
-- url     : https://prove2.me/submissions/bc8f8951-defd-4544-adbb-9d2ddf7bd1a2

import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
import Definitions.hex_2f.hex_7f.Def_Quantum_QuantumEntropy_SandwichedRenyi_Theorem1
import Theorems.hex_d1.hex_19.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDivNN_monotone


set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ 𝒦 : Type u} [Qudit ℋ] [Nontrivial ℋ] [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦) {α : ℝ}
    (hα_ge : (1 : ℝ) / 2 ≤ α) (hα_ne1 : α ≠ 1)
    {ρ σ : L ℋ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (_hσpd : IsPositiveDefinite σ) :
    sandwichedRenyiDivNN α (Φ.toFun ρ) (Φ.toFun σ) ≤
      sandwichedRenyiDivNN α ρ σ := by
  exact sandwichedRenyiDivNN_monotone Φ hα_ge hα_ne1
    ((LinearMap.nonneg_iff_isPositive ρ).2 hρ.1)
    ((LinearMap.nonneg_iff_isPositive σ).2 hσ.1)
end SandwichedRenyiRelativeEntropy
