-- Prove2me | Theorems.hex_34.hex_1e.Thm_GlobalTheory_TwistChoice_exists_pull
-- name    : GlobalTheory.TwistChoice.exists_pull
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:46:55.520973+00:00
-- url     : https://prove2.me/theorems/341ebbe0-8ebe-54f3-8a0b-a25691ba0991
-- title:
--   Twist Choice: exists pull
-- statement:
--   The Twist Choice construction uses the exists pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L176-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L176-L180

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

theorem GlobalTheory.TwistChoice.exists_pull {L K A B Γ Δ : Type} [Field L] [Field K] [CommRing A] [CommRing B] [Group Γ] [Group Δ] (e : L →+* K)
    (m : A →+* B) (m' : B →+* K) (χ : Δ →* Aˣ) (a : Γ →* Δ) {n : ℕ} (hn : 0 < n) {z : L} (hz : IsPrimitiveRoot z n)
    (h : ∀ δ, χ δ ^ n = 1) : ∃ ψ : Γ →* Lˣ, ∀ g, e (ψ g : L) = m' (m (χ (a g) : A)) := by sorry
