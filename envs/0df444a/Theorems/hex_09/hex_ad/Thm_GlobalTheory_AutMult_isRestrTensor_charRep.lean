-- Prove2me | Theorems.hex_09.hex_ad.Thm_GlobalTheory_AutMult_isRestrTensor_charRep
-- name    : GlobalTheory.AutMult.isRestrTensor_charRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:22:31.83363+00:00
-- url     : https://prove2.me/theorems/09adf2e0-b09c-5963-a6b0-8dd3983d5183
-- title:
--   Aut Mult: is Restr Tensor char Rep
-- statement:
--   The Aut Mult construction uses the is Restr Tensor char Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ToContinuousLinearMapMemHomIn.lean#L364-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ToContinuousLinearMapMemHomIn.lean#L364-L379

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_64.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotForallNonemptyLocP
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Definitions.hex_b1.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ToContinuousLinearMapMemHomIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.CuspMult GlobalTheory.SmallThetaModules UniformSpace Filter
open Formalism.MainNotions.KudlaSiegelWeil (Restr)
open scoped InnerProductSpace ComplexConjugate TensorProduct
open GlobalTheory GlobalTheory.AutMult

theorem GlobalTheory.AutMult.isRestrTensor_charRep {ι G : Type} {Γ : ι → Type} [Group G] [∀ i, Group (Γ i)] (p : ∀ i, G →* Γ i)
    (χ : ∀ i, Γ i →* Circle) (ψ : G →* Circle) (h : ∀ g, ∀ᶠ i in cofinite, χ i (p i g) = 1)
    (hψ : ∀ g, (ψ g : ℂ) = ∏ᶠ i, (χ i (p i g) : ℂ)) :
    IsRestrTensor p (fun i => charRep (χ i)) (fun _ => 1) (charRep ψ) fun y => ∏ᶠ i, y i := by sorry
