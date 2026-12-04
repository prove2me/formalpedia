-- Prove2me | Theorems.hex_2a.hex_8e.Thm_GlobalTheory_FunObj_LocTensor_exists_tensor
-- name    : GlobalTheory.FunObj.LocTensor.exists_tensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:02:57.632384+00:00
-- url     : https://prove2.me/theorems/2a8ec91b-9bd8-5390-a51c-3f4aa24c7aab
-- title:
--   Loc Tensor: exists tensor
-- statement:
--   The Loc Tensor construction uses the exists tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasLocalSmall.lean#L229-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasLocalSmall.lean#L229-L269

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_9b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasLocalSmall
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.LocTensor
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV ValuativeRel GlobalTheory.PlaceModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}

theorem GlobalTheory.FunObj.LocTensor.exists_tensor {S' T' : HSp D} {ΛS' : Submodule (𝓞 D.host.E) (Fin S'.rank → D.host.E)}
    {ΛT' : Submodule (𝓞 D.host.E) (Fin T'.rank → D.host.E)} {ψ : AddChar (AF D.host.F) ℂ} {θ sS sT sS' sT'}
    (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) (hS' : IsSelfDualC S' ΛS') (hT' : IsSelfDualC T' ΛT') {e : AE D}
    {P : Finset (Pl D.host.E)} (he : IsIdemSum e P) {f₀ : WO S T → ℂ} (h₀ : IsVacO ψ θ S T sS sT ΛS ΛT f₀)
    {f₀' : WO S' T' → ℂ} (h₀' : IsVacO ψ θ S' T' sS' sT' ΛS' ΛT' f₀') (β₁ β₂ β₃ β₄) (n : Pl D.host.E → ℕ)
    (F : WO S T → WO S' T' → ℂ)
    (h1 : ∀ x y u v, (∀ w ∈ P, GivenAdm.CongM (unifAt w ^ n w) (locM β₁ β₂ w u)) →
      (∀ w ∈ P, GivenAdm.CongM (unifAt w ^ n w) (locM β₃ β₄ w v)) → F (x + u) (y + v) = F x y)
    (h2 : ∀ x y, F x y ≠ 0 → ∀ w ∈ P, (∀ i j, locM β₁ β₂ w x i j ∈ 𝒪[Kw w]) ∧ ∀ i j, locM β₃ β₄ w y i j ∈ 𝒪[Kw w]) :
    ∃ (τ : (Unit × (WO S T → ℂ)) × (WO S' T' → ℂ) →₀ ℂ) (φ₁ : _ → WO S T → ℂ) (φ₂ : _ → WO S' T' → ℂ),
      (∀ d ∈ τ.support, (IsSBHalf e (latO S T ΛS ΛT fun _ => True) (φ₁ d) ∧
        IsThetaAt ψ (symplO S T) (heisO ψ S T) e (latO S T ΛS ΛT fun _ => True) 1 f₀ (φ₁ d) d.1.2) ∧
        IsSBHalf e (latO S' T' ΛS' ΛT' fun _ => True) (φ₂ d) ∧
        IsThetaAt ψ (symplO S' T') (heisO ψ S' T') e (latO S' T' ΛS' ΛT' fun _ => True) 1 f₀' (φ₂ d) d.2) ∧
      ∀ x y, IsHalf e x → IsHalf e y → (τ.sum fun d c => c * (φ₁ d x * φ₂ d y)) = F x y := by sorry
