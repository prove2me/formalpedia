-- Prove2me | solution 1 for GlobalTheory.StabCosets.gaussSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:34:05.685609+00:00
-- url     : https://prove2.me/submissions/6ab521c9-5b11-4011-b057-a4749654f390

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_6c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryMulVecEqOfFormEqStatement
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosets
import Theorems.hex_4c.hex_d8.Thm_GlobalTheory_GaussMean_gauss_pos
import Theorems.hex_cb.hex_77.Thm_GlobalTheory_PointLattice_lamX_eq_globLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
open GlobalTheory GlobalTheory.StabCosets
open GlobalTheory.RatDiscrete IsDedekindDomain
variable (I : AutInst)
variable {I}
theorem solution (β : I.E) (g : I.GA) :
    gaussSum I β g = ∑' y : {y : Fin I.n → I.E // star y ⬝ᵥ (I.J *ᵥ y) = β}, gaussAt I y.1 g := by
  classical
  have hL : lamX I g = lamX I (1, g.2) := by
    rw [GlobalTheory.PointLattice.lamX_eq_globLat, GlobalTheory.PointLattice.lamX_eq_globLat]
  have hF : ∀ y : Fin I.n → I.E,
      ENNReal.ofReal (∏ v, gauss (((uMat (g.1 v))⁻¹ * (I.P v)⁻¹) *ᵥ fun i => I.φ v (y i))) =
        ∏ v, ENNReal.ofReal (gauss ((uMat (g.1 v))⁻¹ *ᵥ infVec I v y)) := by
    intro y
    rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => (gauss_pos _).le)]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← Matrix.mulVec_mulVec]
    rfl
  have h1 := tsum_subtype {y : Fin I.n → I.E | y ∈ lamX I g ∧ star y ⬝ᵥ (I.J *ᵥ y) = β}
    (fun y => ENNReal.ofReal (∏ v, gauss (((uMat (g.1 v))⁻¹ * (I.P v)⁻¹) *ᵥ fun i => I.φ v (y i))))
  have h2 := tsum_subtype {y : Fin I.n → I.E | star y ⬝ᵥ (I.J *ᵥ y) = β} (fun y => gaussAt I y g)
  unfold GlobalTheory.GaussMean.gaussSum
  refine h1.trans (Eq.trans ?_ h2.symm)
  congr 1
  funext y
  by_cases hy : y ∈ lamX I (1, g.2) <;> by_cases hq : star y ⬝ᵥ (I.J *ᵥ y) = β <;>
    simp [Set.indicator, gaussAt, hL, hF, hy, hq]
