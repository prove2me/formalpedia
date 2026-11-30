-- Prove2me | Theorems.hex_3a.hex_5c.Thm_GlobalTheory_SmGL_IndTensor_tensorMap_surjective
-- name    : GlobalTheory.SmGL.IndTensor.tensorMap_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:01:17.152208+00:00
-- url     : https://prove2.me/theorems/3a5c18de-525e-5e60-8bd3-6fc4136500d6
-- title:
--   Ind Tensor: tensor Map surjective
-- statement:
--   The Ind Tensor construction uses the tensor Map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormalisedInductionProductParabolicPiTensor.lean#L218-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormalisedInductionProductParabolicPiTensor.lean#L218-L260

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_a5.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalisedInductionProductParabolicPiTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.IndDual
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.IndTensor
variable {α : Type} [Fintype α] {G V : α → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {P : ∀ i, Subgroup (G i)} (τ : ∀ i, Representation ℂ (P i) (V i))
variable (ρ : Representation ℂ (Subgroup.pi Set.univ P) (⨂[ℂ] i, V i))
  (hρ : ∀ p, ρ p = piTensor τ fun i => ⟨p.1 i, p.2 i trivial⟩)

theorem GlobalTheory.SmGL.IndTensor.tensorMap_surjective [∀ i, T2Space (G i)] (hτ : ∀ i, IsSmooth (τ i)) {K : ∀ i, Subgroup (G i)}
    (hP : ∀ i, IsClosed (P i : Set (G i))) (hK : ∀ i, IsCompact (K i : Set (G i)))
    (hPK : ∀ i (g : G i), ∃ p ∈ P i, ∃ x ∈ K i, g = p * x)
    (hb : ∀ i, ∀ U ∈ nhds (1 : G i), ∃ J : Subgroup (G i), IsOpen (J : Set (G i)) ∧ (J : Set (G i)) ⊆ U ∧
      J ≤ K i ∧ ∀ x ∈ K i, ∀ j ∈ J, x * j * x⁻¹ ∈ J) :
    Function.Surjective (tensorMap τ ρ hρ) := by sorry
