-- Prove2me | solution 1 for UmegakiDPI.faithfulApprox_toFun_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:55:12.487237+00:00
-- url     : https://prove2.me/submissions/265be1ab-5cc8-4edc-94a7-f544a9251761

import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_2d.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_Continuity
import Theorems.hex_4a.hex_62.Thm_UmegakiDPI_tr_eq_re

set_option autoImplicit true
open UmegakiDPI
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace UmegakiDPI
theorem _root_.solution {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {τ : L ℋ} (hτ : 0 ≤ τ) :
    (faithfulApprox Φ lam hlam0 hlam1).toFun τ =
      ((1 - lam : ℝ) : ℂ) • Φ.toFun τ +
        ((lam * ((Tr τ).re /
          (Module.finrank ℂ 𝒦 : ℝ)) : ℝ) : ℂ) • (1 : L 𝒦) := by
  have hdepol : ((lam : ℝ) : ℂ) •
      (depolarizingChannel ℋ 𝒦).toFun τ =
        ((lam * ((Tr τ).re /
          (Module.finrank ℂ 𝒦 : ℝ)) : ℝ) : ℂ) • (1 : L 𝒦) := by
    change ((lam : ℝ) : ℂ) •
      ((Tr τ /
        (Module.finrank ℂ 𝒦 : ℂ)) • (1 : L 𝒦)) = _
    rw [smul_smul]
    congr 1
    nth_rewrite 1 [tr_eq_re hτ]
    push_cast
    ring
  change ((1 - lam : ℝ) : ℂ) • Φ.toFun τ +
    ((lam : ℝ) : ℂ) •
      (depolarizingChannel ℋ 𝒦).toFun τ = _
  rw [hdepol]
end UmegakiDPI
