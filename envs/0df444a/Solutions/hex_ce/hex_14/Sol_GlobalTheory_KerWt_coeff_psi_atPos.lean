-- Prove2me | solution 1 for GlobalTheory.KerWt.coeff_psi_atPos
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:28:17.64481+00:00
-- url     : https://prove2.me/submissions/dbb9457c-b8f3-4d28-a119-77fa05549333

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Theorems.hex_18.hex_7a.Thm_GlobalTheory_KerWt_psi_monomial
import Theorems.hex_ff.hex_5b.Thm_P2M_GlobalTheory_KerWt_psi_psi__ab96f9ac32ed
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.KerWt
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
open MvPolynomial Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {n : ℕ} {ι : Type}
theorem solution (τ : ι) (π : MvPolynomial (Fin n × Fin n) K →ₗ[K] MvPolynomial (Fin n × Fin n) K) (Q : Pol K ι n)
    (r : Off ι n τ →₀ ℕ) : coeff r (psi τ (atPos τ π Q)) = π (coeff r (psi τ Q)) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial m c =>
    have h : (monomial m c : Pol K ι n) = c • basisMonomials _ K m := by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
    have h2 : (monomial (gOf τ m) c : MvPolynomial (Fin n × Fin n) K) = c • monomial (gOf τ m) 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [psi_monomial, h, map_smul, atPos, Module.Basis.constr_basis, map_smul, psi_psi', coeff_smul, coeff_monomial, coeff_monomial, h2]
    split_ifs
    · rw [map_smul]
    · rw [smul_zero, map_zero]
  | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
