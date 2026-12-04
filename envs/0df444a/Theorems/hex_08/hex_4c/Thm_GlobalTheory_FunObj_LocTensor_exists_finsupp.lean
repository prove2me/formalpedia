-- Prove2me | Theorems.hex_08.hex_4c.Thm_GlobalTheory_FunObj_LocTensor_exists_finsupp
-- name    : GlobalTheory.FunObj.LocTensor.exists_finsupp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:02:23.541095+00:00
-- url     : https://prove2.me/theorems/084c3cc3-4c55-5a8e-9a35-ffe4953abbb8
-- title:
--   Loc Tensor: exists finsupp
-- statement:
--   The Loc Tensor construction uses the exists finsupp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasLocalSmall.lean#L21-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasLocalSmall.lean#L21-L69

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_9b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasLocalSmall
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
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

theorem GlobalTheory.FunObj.LocTensor.exists_finsupp {X Y V₁ V₂ ι : Type} [AddCommGroup V₁] [Module ℂ V₁] (S : Submodule ℂ (X → ℂ)) (Q : (Y → ℂ) → Prop)
    (T₁ : (X → ℂ) →ₗ[ℂ] V₁) (T₂ : (Y → ℂ) → V₂) {h : X → ℂ} (hS : h ∈ S) (h0 : T₁ h ≠ 0) (s : Finset ι)
    (a : ι → X → ℂ) (b : ι → Y → ℂ) (ha : ∀ i ∈ s, a i ∈ S) (hb : ∀ i ∈ s, Q (b i)) :
    ∃ (τ : (Unit × V₁) × V₂ →₀ ℂ) (φ₁ : _ → X → ℂ) (φ₂ : _ → Y → ℂ),
      (∀ d ∈ τ.support, (φ₁ d ∈ S ∧ T₁ (φ₁ d) = d.1.2) ∧ Q (φ₂ d) ∧ T₂ (φ₂ d) = d.2) ∧
      ∀ x y, (τ.sum fun d c => c * (φ₁ d x * φ₂ d y)) = ∑ i ∈ s, a i x * b i y := by sorry
