-- Prove2me | solution 1 for GlobalTheory.FlatModel.norm_coe_of_isUnit_padicComplexInt
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T21:00:11.551488+00:00
-- url     : https://prove2.me/submissions/e778bae6-a842-4178-8e3c-840166226cc2

import Mathlib
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAt
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_35.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityStatementHolds
import Definitions.hex_6e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsIntegralCoeffZeroMulOfAevalInv
import Definitions.hex_17.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitOfTestPointEstimate
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
open GlobalTheory GlobalTheory.FlatModel
theorem _root_.solution (p : ℕ) [Fact p.Prime] (x : 𝓞_ℂ_[p]) (hx : IsUnit x) :
    ‖(x : ℂ_[p])‖ = 1 := by
  have hle : ∀ c : 𝓞_ℂ_[p], ‖(c : ℂ_[p])‖ ≤ 1 := by
    intro c
    have : Valued.v (c : ℂ_[p]) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 c.2
    rw [PadicComplex.norm_eq_norm, Valuation.norm_def]
    have h3 := (Valuation.RankOne.strictMono (Valued.v (R := ℂ_[p]))).monotone
      ((Valued.v (R := ℂ_[p])).restrict_le_iff.2
        (show Valued.v (c : ℂ_[p]) ≤ Valued.v (1 : ℂ_[p]) by simpa using this))
    have h4 : ((Valuation.RankOne.hom (Valued.v (R := ℂ_[p]))
        ((Valued.v (R := ℂ_[p])).restrict 1) : NNReal) : ℝ) = 1 := by simp
    rw [← h4]
    exact_mod_cast h3
  obtain ⟨u, rfl⟩ := hx
  have hm : ((u : 𝓞_ℂ_[p]) : ℂ_[p]) * ((↑u⁻¹ : 𝓞_ℂ_[p]) : ℂ_[p]) = 1 := by
    first
      | (rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one])
      | (have h0 := congrArg (fun z : 𝓞_ℂ_[p] => (z : ℂ_[p])) u.mul_inv
         simp only at h0
         exact_mod_cast h0)
  have a1 := hle u
  have a2 := hle ↑u⁻¹
  have hn' := congrArg norm hm
  rw [norm_mul, norm_one] at hn'
  nlinarith [norm_nonneg ((u : 𝓞_ℂ_[p]) : ℂ_[p]), norm_nonneg ((↑u⁻¹ : 𝓞_ℂ_[p]) : ℂ_[p])]
