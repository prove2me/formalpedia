-- Prove2me | Theorems.hex_05.hex_23.Thm_GlobalTheory_TwistChoice_Follows_samePlace
-- name    : GlobalTheory.TwistChoice.Follows.samePlace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:44:11.118889+00:00
-- url     : https://prove2.me/theorems/0523feec-7c7b-5694-9bd4-6dbaa2540909
-- title:
--   Follows: same Place
-- statement:
--   The Follows construction uses the same Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L606-L615
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L606-L615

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

theorem GlobalTheory.TwistChoice.Follows.samePlace (h : Follows D₀ E₀ D E) {i₀ j₀ : D₀.ntw.Tw} {i j : D.ntw.Tw} (hi : HEq i₀ i) (hj : HEq j₀ j)
    (b b' : Bool) : SamePlace i₀ b j₀ b' ↔ SamePlace i b j b' := by sorry
