-- Prove2me | Theorems.hex_23.hex_cd.Thm_GlobalTheory_WeilDeligne_IsSmooth_eq_one_of_tameGenAt
-- name    : GlobalTheory.WeilDeligne.IsSmooth.eq_one_of_tameGenAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:55:21.359059+00:00
-- url     : https://prove2.me/theorems/23cd04ea-6044-570a-9841-0c4e79925354
-- title:
--   Is Smooth: eq one of tame Gen At
-- statement:
--   The Is Smooth construction uses the eq one of tame Gen At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TeichmullerInertiaLabelCondition.lean#L582-L596
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TeichmullerInertiaLabelCondition.lean#L582-L596

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_41.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TeichmullerRoots
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_25.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootsCharpolyPowEqMapPow
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameGenAt
import Definitions.hex_d5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerMaps
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.CyclotomicNorms Polynomial TensorProduct Module
open GlobalTheory GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
variable [IsAlgClosure E Ω]
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.WeilDeligne.IsSmooth.eq_one_of_tameGenAt {h : IsPlaceOver A w} {M : Type*} [Monoid M]
    {f : Weil h →* M} (hf : IsSmooth f) {γ : G E Ω} (hγ : TameGenAt A γ)
    (h1 : f (ineIncl h ⟨γ, hγ.1⟩) = 1) (h2 : ∀ σ : Weil h, (σ : G E Ω) ∈ Wild E A → f σ = 1)
    (σ : Ine (F := E) A) : f (ineIncl h σ) = 1 := by sorry
