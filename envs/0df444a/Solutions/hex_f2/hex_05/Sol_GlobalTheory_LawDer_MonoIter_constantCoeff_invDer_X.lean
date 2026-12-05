-- Prove2me | solution 1 for GlobalTheory.LawDer.MonoIter.constantCoeff_invDer_X
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:23:54.472528+00:00
-- url     : https://prove2.me/submissions/7ee9f823-bb76-45f4-8b8e-7cb6fddd466f

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationCoeffEqZeroOfDegreeLtStatement
import Definitions.hex_80.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawIsLinearStatement
import Definitions.hex_31.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawLeibnizStatement
import Definitions.hex_7a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationMonomial
import Theorems.hex_ac.hex_cf.Thm_GlobalTheory_LawDer_MonoIter_coeff_inr_of_unit
import Theorems.hex_6e.hex_02.Thm_GlobalTheory_LawDer_MonoIter_constantCoeff_atZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LawDer GlobalTheory.LawDer.MonoIter
variable {R : Type} [CommRing R] {d : ℕ}
theorem solution (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R)
    (hc : ∀ i, constantCoeff (μ i) = 0)
    (hunit : op μ (fun i => (X i : MvPowerSeries (Fin d) R)) (fun _ : Fin d => 0) = fun i => X i)
    (hswap : ∀ i, swap (μ i) = μ i) (u : Fin d → R) (i : Fin d) :
    constantCoeff (invDer μ u (X i)) = u i := by
  have hμ : HasSubst μ := hasSubst_of_constantCoeff_zero hc
  have hp : ∀ k, constantCoeff (pderiv R (Sum.inr k) (μ i)) = if k = i then 1 else 0 := by
    intro k
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add, coeff_inr_of_unit μ hunit hswap]
    simp
  simp only [invDer, subst_X hμ, map_sum, smul_eq_C_mul, map_mul, constantCoeff_C,
    constantCoeff_atZero, hp]
  simp
