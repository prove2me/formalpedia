-- Prove2me | Theorems.hex_18.hex_1d.Thm_GlobalTheory_TwistChoice_exists_madeFrom
-- name    : GlobalTheory.TwistChoice.exists_madeFrom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:49:04.837566+00:00
-- url     : https://prove2.me/theorems/181d0b6c-7d7c-52b9-8d71-567302dbb4ce
-- title:
--   Twist Choice: exists made From
-- statement:
--   The Twist Choice construction uses the exists made From property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L773-L797
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L773-L797

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}

theorem GlobalTheory.TwistChoice.exists_madeFrom {𝒬 : ∀ D : D7, NChoice D → IntegralHeckeForms.XD D → Prop} {N₀ : D₀.ntw.Tw → ℕ} {A : Finset ℕ}
    (hI : FirstInputs D₀ E₀ N₀) (h : TwoSteps (RebuildTied 𝒬) A D₀ E₀) :
    ∃ (D : D7) (C : NChoice D) (E : IntegralHeckeForms.XD D), 𝒬 D C E ∧ NChTie D C ∧ IsGalois ℚ ↥D.LL0 ∧ MadeFrom D₀ E₀ N₀ A D C E := by sorry
