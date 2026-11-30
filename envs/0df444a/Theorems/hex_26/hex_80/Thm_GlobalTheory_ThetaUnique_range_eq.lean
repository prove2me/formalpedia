-- Prove2me | Theorems.hex_26.hex_80.Thm_GlobalTheory_ThetaUnique_range_eq
-- name    : GlobalTheory.ThetaUnique.range_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:56:31.581132+00:00
-- url     : https://prove2.me/theorems/26808cb1-fc12-4d6c-b3fc-4fbbe94d6191
-- title:
--   Theta Unique: range eq
-- statement:
--   The Theta Unique construction uses the range eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaCorrespondenceFockDsUniqueness.lean#L167-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaCorrespondenceFockDsUniqueness.lean#L167-L226

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_a4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHarishChandraDiscreteSeriesStatement
import Definitions.hex_e0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirstStatement
import Definitions.hex_59.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockMinimalKTypeSecondMemberStatement
import Definitions.hex_2b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeUniqueAndDegWEqStatement
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockModelDualPairCasimirApplyStatement
import Definitions.hex_2e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasimirNumberIdentityDualPairStatement
import Definitions.hex_79.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestLeastDegreeMirror
import Definitions.hex_a9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbedsOfLowestTypeStatement
import Definitions.hex_e5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypesJointHarmonicShapeStatement
import Definitions.hex_3b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockKsetPreservesHomogeneousDegreeStatement
import Definitions.hex_06.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialKFiniteBothMembersStatement
import Definitions.hex_49.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalForallMapMemStatement
import Definitions.hex_72.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointIntertwinerDiscreteSeriesDescendsStatement
import Definitions.hex_56.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearMapTensorOfPairingStatement
import Definitions.hex_91.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceFockDsUniqueness
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaUnique
variable {p q r s : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {a₁ : Mat p q →ₗ[ℂ] Module.End ℂ V} {a₂ : Mat r s →ₗ[ℂ] Module.End ℂ V}

theorem GlobalTheory.ThetaUnique.range_eq (M₁ : GKMod p q) (hI : IrrGK M₁) (M₂ B : GKMod r s) (hB : IrrGK B) {Φ : V}
    (key : ∀ (M : GKMod r s) (f : V →ₗ[ℂ] M₁.V ⊗[ℂ] M.V),
      (∀ Z, f ∘ₗ a₁ Z = TensorProduct.map (M₁.act Z) LinearMap.id ∘ₗ f) →
      (∀ Z, f ∘ₗ a₂ Z = TensorProduct.map LinearMap.id (M.act Z) ∘ₗ f) → f Φ = 0 → f = 0)
    (f : V →ₗ[ℂ] M₁.V ⊗[ℂ] M₂.V)
    (hf₁ : ∀ Z, f ∘ₗ a₁ Z = TensorProduct.map (M₁.act Z) LinearMap.id ∘ₗ f)
    (hf₂ : ∀ Z, f ∘ₗ a₂ Z = TensorProduct.map LinearMap.id (M₂.act Z) ∘ₗ f)
    (e : B.V →ₗ[ℂ] M₂.V) (he : ∀ Z x, e (B.act Z x) = M₂.act Z (e x))
    {v : M₁.V} (hv : v ≠ 0) {v' : B.V} (hv' : v' ≠ 0) (hΦ : f Φ = v ⊗ₜ e v') :
    LinearMap.range f =
      LinearMap.range (TensorProduct.map LinearMap.id (LinearMap.range e).subtype) := by sorry
