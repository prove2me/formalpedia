-- Prove2me | Theorems.hex_2e.hex_3b.Thm_HeckeCharacterValueBounds_GlobalTheory_CompanionTheory_CharValues_exists_approx
-- name    : HeckeCharacterValueBounds.GlobalTheory.CompanionTheory.CharValues.exists_approx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:28:44.740245+00:00
-- url     : https://prove2.me/theorems/2e3bf283-9f56-5c5b-8d6b-c04d9acaf7a9
-- title:
--   Char Values: exists approx
-- statement:
--   The Char Values construction uses the exists approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeCharacterFiniteOrderValuesInField.lean#L71-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeCharacterFiniteOrderValuesInField.lean#L71-L96

import Mathlib
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_ef.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocKIntMem
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_ca.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharacterFiniteOrderValuesInField
import Theorems.hex_7c.hex_e1.Thm_GlobalTheory_AdeleBaseChange_exists_approx
import Theorems.hex_e9.hex_6e.Thm_GlobalTheory_TameVal_exists_approx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterValueBounds
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle GlobalTheory.ConstRatio
open HeckeCharacterValueBounds.GlobalTheory HeckeCharacterValueBounds.GlobalTheory.CompanionTheory HeckeCharacterValueBounds.GlobalTheory.CompanionTheory.CharValues
open Formalism.L2.Host
variable {E : Type} [Field E] [NumberField E]

theorem HeckeCharacterValueBounds.GlobalTheory.CompanionTheory.CharValues.exists_approx (S : Finset (HeightOneSpectrum (𝓞 E))) (t : HeightOneSpectrum (𝓞 E) → 𝓞 E) (m : HeightOneSpectrum (𝓞 E) → ℕ)
    (ht : ∀ v, t v ≠ 0) : ∃ y : 𝓞 E, ∀ v ∈ S,
      v.valuation E ((y : E) - (t v : E)) ≤ WithZero.exp (-((m v : ℤ) + 1)) * v.valuation E (t v : E) := by sorry
