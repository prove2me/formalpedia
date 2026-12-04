-- Prove2me | solution 1 for GlobalTheory.InertDoubleCoset.lift_dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:06:23.783863+00:00
-- url     : https://prove2.me/submissions/ca315c41-463c-4364-92b8-c2eab7dc0718

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLift
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralFiniteAdelesTensorIffLocalOrdersStatement
import Definitions.hex_d4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitarStatement
import Definitions.hex_86.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabilisesCompletedLatticeIffLocalMatrixIntegralStatement
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisorsStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertAtOfUniqueUnramifiedPrimeStatement
import Definitions.hex_02.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsComplexConjIsometryInertCompletionStatement
import Definitions.hex_ec.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingEquivTensorInertAdicCompletionStatement
import Definitions.hex_5b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMemIntegralUnitaryDoubleCosetOfGLnDoubleCStatement
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertDoubleCoset
open Formalism.UG
open scoped Matrix
variable {G Γ : Type} [Group G] [Group Γ] {φ : G →* Γ} {S : Subgroup G} {Kp : G → Prop} {U K₀ : Subgroup Γ}
namespace GlobalTheory.InertDoubleCoset
theorem _root_.solution (hinj : ∀ g ∈ S, ∀ g' ∈ S, φ g = φ g' → g = g') (hsurj : ∀ u ∈ U, ∃ g ∈ S, φ g = u)
    (hlev : ∀ g ∈ S, Kp g ↔ φ g ∈ K₀) {g g' : G} (hg : g ∈ S) (hg' : g' ∈ S)
    (h : ∃ k₁ ∈ U ⊓ K₀, ∃ k₂ ∈ U ⊓ K₀, φ g' = k₁ * φ g * k₂) :
    ∃ a b, Kp a ∧ a ∈ S ∧ Kp b ∧ b ∈ S ∧ g' = a * g * b := by
  obtain ⟨k₁, hk₁, k₂, hk₂, e⟩ := h
  obtain ⟨a, ha, rfl⟩ := hsurj k₁ hk₁.1
  obtain ⟨b, hb, rfl⟩ := hsurj k₂ hk₂.1
  exact ⟨a, b, (hlev a ha).2 hk₁.2, ha, (hlev b hb).2 hk₂.2, hb,
    hinj _ hg' _ (mul_mem (mul_mem ha hg) hb) (by rw [e, map_mul, map_mul])⟩
end GlobalTheory.InertDoubleCoset
