-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinDiscN.linearIndependent_of_not_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:16:57.474972+00:00
-- url     : https://prove2.me/submissions/589d2d15-ed6e-4502-8ad7-d4066f4f2449

import Mathlib
import Definitions.hex_57.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_FinCut
import Definitions.hex_86.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleDiscreteSpaces
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_2d.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiscreteSpectrum
import Theorems.hex_2d.hex_91.Thm_GlobalTheory_CompanionTheory_FinDiscN_isSimple_toR
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a3.hex_05.Thm_Formalism_IndefR_Cx_CxCore_stable
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_57.Thm_GlobalTheory_HeckeOrthSum_IsPosOn_iSupIndep
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_fe.hex_17.Thm_GlobalTheory_IsSymplecticFamily_linearIndependent
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.One PositivityTheory.Rg.Rs
open GlobalTheory.CuspRep.LocEx GlobalTheory.DiscLocEx GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDiscN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace GlobalTheory.CompanionTheory.FinDiscN
theorem _root_.solution {ι : Type*} (V : ι → Submodule ℂ (Sm E N)) (hV : ∀ i, IsDiscrete (V i))
    (hne : ∀ i j, Nonempty (toR (V i) (hV i).stable ≃ₗ[OpAlg E N] toR (V j) (hV j).stable) → i = j)
    (ψ : ι → Sm E N) (hψ : ∀ i, ψ i ∈ V i) (h0 : ∀ i, ψ i ≠ 0) : LinearIndependent ℂ ψ := by
  classical
  have hs : ∀ i, IsSimpleModule (OpAlg E N) (toR (V i) (hV i).stable) := fun i => isSimple_toR (hV i)
  let c : ι → Submodule (OpAlg E N) (Sm E N) := fun i => isotypicComponent (OpAlg E N) (Sm E N) (toR (V i) (hV i).stable)
  have hcm : ∀ i, c i ∈ isotypicComponents (OpAlg E N) (Sm E N) := fun i => ⟨_, hs i, rfl⟩
  have hle : ∀ i, toR (V i) (hV i).stable ≤ c i := fun i => Submodule.le_isotypicComponent _
  have hinj : ∀ i j, c i = c j → i = j := fun i j e => by
    have h1 : toR (V i) (hV i).stable ≤ c j := e ▸ hle i
    obtain ⟨e'⟩ := isIsotypicOfType_submodule_iff.mp
      (IsIsotypicOfType.isotypicComponent (OpAlg E N) (Sm E N) (toR (V j) (hV j).stable)) _ h1
    exact hne i j ⟨e'⟩
  have hind := sSupIndep_isotypicComponents (OpAlg E N) (Sm E N)
  have hC : iSupIndep V := by
    intro i
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have h1 : x ∈ c i := hle i hx
    have h2 : (⨆ (j) (_ : j ≠ i), V j) ≤
        (sSup (isotypicComponents (OpAlg E N) (Sm E N) \ {c i})).restrictScalars ℂ := by
      refine iSup₂_le fun j hj y hy => ?_
      have hm : c j ∈ isotypicComponents (OpAlg E N) (Sm E N) \ {c i} := ⟨hcm j, fun e => hj (hinj _ _ e)⟩
      exact le_sSup hm (hle j hy)
    exact Submodule.disjoint_def.1 (hind (hcm i)) x h1 (h2 hx')
  exact hC.linearIndependent V hψ h0
end GlobalTheory.CompanionTheory.FinDiscN
