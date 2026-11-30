-- Prove2me | Theorems.hex_3e.hex_8a.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_valS_detA_le
-- name    : Formalism.MainNotions.G.GLWeightTheory.mul_valS_detA_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:47:02.697914+00:00
-- url     : https://prove2.me/theorems/3e8a6372-964b-44e6-970f-020d6944f70e
-- title:
--   GLWeight Theory: mul val S det A le
-- statement:
--   The GLWeight Theory construction uses the mul val S det A le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IdentityEvaluationGenericMatrix.lean#L122-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IdentityEvaluationGenericMatrix.lean#L122-L175

import Definitions.hex_82.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MulLaurentSup
import Definitions.hex_81.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IdentityEvaluationGenericMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Classical

theorem Formalism.MainNotions.G.GLWeightTheory.mul_valS_detA_le {R : Type} [Field R] {ι : Type} (LL : Letters ι) {r : ℕ} [NeZero r]
    (A : Fin r → ι) (hA : Function.Injective A) (hv : ∀ l, LL.vec (A l) = true) (S' : Set ι) :
    valS LL S' (detA (R := R) A) ≤ ((1 : ℤ) : WithTop ℤ) := by sorry
