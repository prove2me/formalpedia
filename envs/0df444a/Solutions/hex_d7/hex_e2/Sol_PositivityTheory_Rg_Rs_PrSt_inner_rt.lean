-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.PrSt.inner_rt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:13:00.770466+00:00
-- url     : https://prove2.me/submissions/514f1598-3691-4ea2-8c64-8a44528e3163

import Definitions.hex_38.hex_cf.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAut
import Definitions.hex_37.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LintegralMulRight
import Definitions.hex_7f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormEqOwnRealLieSmoothing
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrowthOfTame
import Definitions.hex_0c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteLeOfClosureClasses
import Definitions.hex_37.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CasimirEigenOrthogonal
import Definitions.hex_00.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieSkewAdjointMatrix
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_71.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_IsStableSquareIntegrableForms
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_9e.hex_09.Thm_GlobalTheory_AutMult_inner_map_map
import Theorems.hex_03.hex_81.Thm_GlobalTheory_AutomorphicL2Unitary_norm_R
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_ea.hex_48.Thm_P2M_GlobalTheory_CuspRep_CuspidalL2GL_R_toL2__fd05cd46c2d5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PrSt
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
open GlobalTheory.CapOrth
variable {μ : Measure (GA E N)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {W : Submodule ℂ (Sm E N)}
  (h : ∀ φ ∈ W, MemL2Quotient (latticeGL E N) μ φ.1)
namespace PositivityTheory.Rg.Rs.PrSt
theorem _root_.solution {g : GA E N} (hg : ∀ φ ∈ W, rt E N g φ ∈ W) (hg' : ∀ φ ∈ W, rt E N g⁻¹ φ ∈ W) {φ ψ : Sm E N}
    (hφ : φ ∈ W) (hψ : ψ ∈ W) :
    inner ℂ (cls h (rt E N g φ)) (cls h ψ) = inner ℂ (cls h φ) (cls h (rt E N g⁻¹ ψ)) := by
  have hrr : rt E N g (rt E N g⁻¹ ψ) = ψ := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have e : toL2ₗ μ W h ⟨ψ, hψ⟩ = R (latticeGL E N) μ g (toL2ₗ μ W h ⟨rt E N g⁻¹ ψ, hg' ψ hψ⟩) := by
    rw [R_toL2ₗ h ⟨_, hg' ψ hψ⟩ (by rw [hrr]; exact hψ)]
    exact congrArg _ (Subtype.ext hrr.symm)
  rw [cls_mk h (hg φ hφ), cls_mk h hψ, cls_mk h hφ, cls_mk h (hg' ψ hψ), ← R_toL2ₗ h ⟨φ, hφ⟩ (hg φ hφ), e]
  let Ui : L2 (latticeGL E N) μ →ₗᵢ[ℂ] L2 (latticeGL E N) μ := ⟨(R (latticeGL E N) μ g).toLinearMap, norm_R g⟩
  exact Ui.inner_map_map _ _
end PositivityTheory.Rg.Rs.PrSt
