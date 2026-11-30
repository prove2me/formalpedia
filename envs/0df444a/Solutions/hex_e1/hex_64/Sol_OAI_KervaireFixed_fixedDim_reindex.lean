-- Prove2me | solution 1 for OAI.KervaireFixed.fixedDim_reindex
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T19:39:53.289451+00:00
-- url     : https://prove2.me/submissions/5ab30948-3f14-486e-8c13-12fd3895cc9f

import Mathlib
import Definitions.hex_99.hex_e0.Def_Kervaire
import Definitions.hex_0f.hex_79.Def_OAI_GroupTheory_Kervaire_Reductions
import Definitions.hex_ba.hex_3e.Def_OAI_GroupTheory_Kervaire_PermutationCycles
import Definitions.hex_f1.hex_d5.Def_OAI_GroupTheory_Kervaire_Components
import Definitions.hex_ae.hex_92.Def_OAI_GroupTheory_Kervaire_Suppression
import Definitions.hex_9c.hex_f3.Def_OAI_GroupTheory_Kervaire_ComponentFibers
import Definitions.hex_37.hex_a0.Def_OAI_GroupTheory_Kervaire_StrongLimits
import Definitions.hex_a0.hex_98.Def_OAI_GroupTheory_Kervaire_SpectralMeasures
import Definitions.hex_ea.hex_34.Def_OAI_GroupTheory_Kervaire_SpectralLogarithm
import Definitions.hex_40.hex_aa.Def_OAI_GroupTheory_Kervaire_ScalarPhase
import Definitions.hex_83.hex_eb.Def_OAI_GroupTheory_Kervaire_TraceCalculus
import Definitions.hex_a5.hex_bd.Def_OAI_GroupTheory_Kervaire_SpectralApproximation
import Definitions.hex_e8.hex_5f.Def_OAI_GroupTheory_Kervaire_PhaseSubadditivity
import Definitions.hex_f8.hex_a0.Def_OAI_GroupTheory_Kervaire_PhaseNaturality
import Definitions.hex_3f.hex_e9.Def_OAI_GroupTheory_Kervaire_PhaseGrids
import Definitions.hex_89.hex_08.Def_OAI_GroupTheory_Kervaire_RegularOperators
import Definitions.hex_91.hex_da.Def_OAI_GroupTheory_Kervaire_MatrixTrace
import Definitions.hex_7b.hex_3a.Def_OAI_GroupTheory_Kervaire_MatrixShifts
import Definitions.hex_c0.hex_74.Def_OAI_GroupTheory_Kervaire_WeightedCycles
import Definitions.hex_51.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseFaithfulness
import Definitions.hex_16.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseDimension
import Definitions.hex_2e.hex_80.Def_OAI_GroupTheory_Kervaire_MixingOperators
import Definitions.hex_2b.hex_d8.Def_OAI_GroupTheory_Kervaire_HaarCurrents
import Definitions.hex_1a.hex_d8.Def_OAI_GroupTheory_Kervaire_CurrentPullback
import Definitions.hex_9d.hex_75.Def_OAI_GroupTheory_Kervaire_IncidenceSpaces
import Definitions.hex_d1.hex_23.Def_OAI_GroupTheory_Kervaire_IncidenceTangent
import Definitions.hex_c5.hex_1a.Def_OAI_GroupTheory_Kervaire_UnitaryHomotopy
import Definitions.hex_b3.hex_c0.Def_OAI_GroupTheory_Kervaire_IncidenceDegree
import Definitions.hex_d7.hex_21.Def_OAI_GroupTheory_Kervaire_CurrentExistence
import Definitions.hex_58.hex_ef.Def_OAI_GroupTheory_Kervaire_SignedIncidence
import Definitions.hex_ce.hex_1b.Def_OAI_GroupTheory_Kervaire_FixedSpaces

open OAI OAI.KervaireFixed
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff
open NormedSpace Complex
open scoped ContDiff Matrix.Norms.L2Operator
open MeasureTheory Set Filter
open scoped Topology ContDiff
open Matrix
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]


theorem solution (e : I ≃ J) (M : Matrix I I ℂ) :
    fixedDim (Matrix.reindex e e M) = fixedDim M := by
  unfold fixedDim
  let L : (I → ℂ) ≃ₗ[ℂ] (J → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  have hL : ∀ v : I → ℂ, L v = fun j => v (e.symm j) := fun v => rfl
  have key : LinearMap.ker ((Matrix.reindex e e M).mulVecLin - LinearMap.id) =
      (LinearMap.ker (M.mulVecLin - LinearMap.id)).map (L : (I → ℂ) →ₗ[ℂ] (J → ℂ)) := by
    ext w
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
      sub_eq_zero, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · intro hw
      refine ⟨fun i => w (e i), ?_, ?_⟩
      · funext i
        have := congrFun hw (e i)
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply] at this
        rw [← this, Matrix.mulVec, dotProduct]
        exact (Equiv.sum_comp e.symm _).symm.trans (by simp)
      · funext j; rw [hL]; simp
    · rintro ⟨v, hv, rfl⟩
      funext j
      rw [hL]
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
      have := congrFun hv (e.symm j)
      rw [← this, Matrix.mulVec, dotProduct]
      exact Equiv.sum_comp e.symm (fun x => M (e.symm j) x * v x)
  rw [key, LinearEquiv.finrank_map_eq]

