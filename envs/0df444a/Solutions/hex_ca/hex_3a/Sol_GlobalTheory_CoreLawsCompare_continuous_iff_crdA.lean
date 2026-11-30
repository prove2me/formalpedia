-- Prove2me | solution 1 for GlobalTheory.CoreLawsCompare.continuous_iff_crdA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:23:39.227132+00:00
-- url     : https://prove2.me/submissions/e471b9f2-b540-4877-b7e6-eb15a7724599

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_b6.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CuspFormLaws
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_4e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ContinuousIffCrdA
import Theorems.hex_45.hex_f0.Thm_GlobalTheory_CoreLawsCompare_sum_crdA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoreLawsCompare
open NumberField IsDedekindDomain MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct Matrix
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra F E] {r : ℕ} (V : ConjugateFieldNorm.HSpace E r)
omit [IsTotallyReal F] [IsCMField E]
namespace GlobalTheory.CoreLawsCompare
theorem _root_.solution (A : Type) [CommRing A] [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A]
    {X : Type} [TopologicalSpace X] (f : X → A ⊗[F] E) :
    Continuous f ↔ ∀ φ : E →ₗ[F] F, Continuous fun x => crdA A φ (f x) := by
  have : IsModuleTopology A (A ⊗[F] E) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd A (A ⊗[F] E)
  have := IsModuleTopology.toContinuousSMul (R := A) (A := A ⊗[F] E)
  refine ⟨fun h φ => (IsModuleTopology.continuous_of_linearMap (crdA A φ)).comp h, fun h => ?_⟩
  have : f = fun x => ∑ i, crdA A ((Module.finBasis F E).coord i) (f x) • ((1 : A) ⊗ₜ[F] Module.finBasis F E i) :=
    funext fun x => (sum_crdA A (f x)).symm
  rw [this]
  exact continuous_finsetSum _ fun i _ => (h _).fun_smul continuous_const
end GlobalTheory.CoreLawsCompare
