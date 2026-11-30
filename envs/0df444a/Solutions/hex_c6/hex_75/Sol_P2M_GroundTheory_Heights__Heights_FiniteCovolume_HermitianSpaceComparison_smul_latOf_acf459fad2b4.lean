-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_smul_latOf_acf459fad2b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:20:50.433626+00:00
-- url     : https://prove2.me/submissions/f5a938ed-8d4c-48f8-8517-a64e58c27a30

import Mathlib
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
import Definitions.hex_0c.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StDualIndexFinite
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Theorems.hex_f7.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_unitaryEquiv_mulVec_b558bbb7cc78
import Theorems.hex_4a.hex_41.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_mem_latOf_caac081535b1
import Theorems.hex_4a.hex_55.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_unitary_smul_674ec3322028

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type*} {E : Type} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable [IsCMField E]
variable {W : Type*} [AddCommGroup W] [Module E W] {N : ℕ}
variable (h : HermitianForm F E W) (v : Basis (Fin N) E W)
variable {h v}
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
theorem _root_.solution (γ : h.unitaryGroup) (L : Submodule (𝓞 E) (Fin N → E)) :
    γ • latOf v L = latOf v (IndefiniteRowSideFullHecke.FiniteCovolume.act (unitaryEquiv h v γ : GL (Fin N) E) L) := by
  ext x
  change x ∈ ((γ : h.unitaryGroup) : W ≃ₗ[E] W) • latOf v L ↔ _
  rw [AddSubgroup.mem_pointwise_smul_iff_inv_smul_mem,
    show ((γ : W ≃ₗ[E] W))⁻¹ • x = γ⁻¹ • x from rfl, mem_latOf, mem_latOf]
  change _ ↔ v.equivFun x ∈ L.map (IndefiniteRowSideFullHecke.FiniteCovolume.linO (unitaryEquiv h v γ : GL (Fin N) E))
  rw [Submodule.mem_map]
  constructor
  · intro hx
    refine ⟨_, hx, ?_⟩
    change ((unitaryEquiv h v γ : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) *ᵥ _ = _
    rw [unitaryEquiv_mulVec, ← unitary_smul, smul_inv_smul]
  · rintro ⟨z, hz, hzx⟩
    change ((unitaryEquiv h v γ : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) *ᵥ z = _ at hzx
    rw [← v.equivFun.apply_symm_apply z, unitaryEquiv_mulVec, ← unitary_smul] at hzx
    have := v.equivFun.injective hzx
    rw [← this, inv_smul_smul, LinearEquiv.apply_symm_apply]
    exact hz
end GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
