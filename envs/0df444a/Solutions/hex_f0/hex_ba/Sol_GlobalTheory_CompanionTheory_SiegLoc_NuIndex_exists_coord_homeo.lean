-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegLoc.NuIndex.exists_coord_homeo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:29:06.464371+00:00
-- url     : https://prove2.me/submissions/1d9cac94-7991-417d-95b5-6ee121a96870

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_f3.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityLevelFormula
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegLoc GlobalTheory.CompanionTheory.SiegLoc.NuIndex
open MeasureTheory
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {d : ℕ} (bs : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.CompanionTheory.SiegLoc.NuIndex
theorem _root_.solution : ∃ h : (Fv F v ⊗[F] E) ≃ₜ (Fin d → Fv F v),
    ∀ x k, h x k = (Algebra.TensorProduct.basis (Fv F v) bs).repr x k := by
  haveI : IsModuleTopology (Fv F v) (Fv F v ⊗[F] E) := ⟨rfl⟩
  haveI : Module.Finite (Fv F v) (Fv F v ⊗[F] E) := Module.Finite.of_basis (Algebra.TensorProduct.basis (Fv F v) bs)
  haveI : ContinuousAdd (Fv F v ⊗[F] E) := IsModuleTopology.toContinuousAdd (Fv F v) (Fv F v ⊗[F] E)
  let e := (Algebra.TensorProduct.basis (Fv F v) bs).equivFun
  exact ⟨{ toEquiv := e.toEquiv
           continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
           continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap },
    fun x k => rfl⟩
end GlobalTheory.CompanionTheory.SiegLoc.NuIndex
