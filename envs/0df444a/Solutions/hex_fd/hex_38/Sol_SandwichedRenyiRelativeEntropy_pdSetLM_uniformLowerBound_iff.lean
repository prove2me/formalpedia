-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.pdSetLM_uniformLowerBound_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:27.327238+00:00
-- url     : https://prove2.me/submissions/88d99fc0-e7c3-4386-b8df-b7501160b05b

import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
import Theorems.hex_c4.hex_03.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_spectrum_iff

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState
universe u
variable {ℋ : Type u} [Qudit ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution [Nontrivial ℋ] (A : L ℋ) :
    A ∈ pdSetLM (ℋ := ℋ) ↔
      ∃ ε : ℝ, 0 < ε ∧ ((ε : ℂ) • (1 : L ℋ)) ≤ A := by
  letI : IsScalarTower ℝ ℂ (L ℋ) :=
    RestrictScalars.isScalarTower ℝ ℂ (L ℋ)
  have hscalar (ε : ℝ) :
      algebraMap ℝ (L ℋ) ε = (ε : ℂ) • (1 : L ℋ) := by
    ext x
    rfl
  rw [pdSetLM_spectrum_iff]
  constructor
  · rintro ⟨hA_sa, hA_spec⟩
    obtain ⟨ε, hε, hεA⟩ :=
      (CFC.exists_pos_algebraMap_le_iff hA_sa).2 hA_spec
    refine ⟨ε, hε, ?_⟩
    rwa [hscalar ε] at hεA
  · rintro ⟨ε, hε, hεA⟩
    have hεA' : algebraMap ℝ (L ℋ) ε ≤ A := by
      rwa [hscalar ε]
    have hA_sa : IsSelfAdjoint A := by
      have hε_nn : (0 : L ℋ) ≤ algebraMap ℝ (L ℋ) ε := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact smul_nonneg hε.le zero_le_one
      exact IsSelfAdjoint.of_nonneg (hε_nn.trans hεA')
    refine ⟨hA_sa, ?_⟩
    intro x hx
    exact lt_of_lt_of_le hε
      ((algebraMap_le_iff_le_spectrum (R := ℝ)).1 hεA' x hx)
end SandwichedRenyiRelativeEntropy
