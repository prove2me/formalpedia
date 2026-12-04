-- Prove2me | Theorems.hex_2f.hex_d1.Thm_GlobalTheory_WeilDeligne_LabModel_exists_lab_of_order
-- name    : GlobalTheory.WeilDeligne.LabModel.exists_lab_of_order
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:24.250849+00:00
-- url     : https://prove2.me/theorems/2fd1d863-d8cb-59e7-ac4f-36c75d1f014c
-- title:
--   Lab Model: exists lab of order
-- statement:
--   The Lab Model construction uses the exists lab of order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsLabOfOrder.lean#L250-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsLabOfOrder.lean#L250-L345

import Mathlib
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_38.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsLabOfOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.CyclotomicNorms Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.LabModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.WeilDeligne.LabModel.exists_lab_of_order {h : IsPlaceOver A w} {τ : Fbar g →* ℂ} {γ : G E Ω}
    (H : TeichmullerInertiaLabelCondition A w τ γ) (hγ : TameGenAt A γ) {l : ℕ} (hp : l.Prime) (hl : l ∣ g - 1) :
    ∃ (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) (hχ' : IsSmooth χ⁻¹) (c : ZMod g), orderOf c = l ∧
      WD.lab τ γ (WD.lpOfChar h χ hχ) = X - C c ∧
      WD.lab τ γ (WD.lpOfChar h χ⁻¹ hχ') = X - C c⁻¹ := by sorry
