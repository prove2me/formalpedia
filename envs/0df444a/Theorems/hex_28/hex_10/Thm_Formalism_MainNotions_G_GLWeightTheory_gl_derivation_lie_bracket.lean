-- Prove2me | Theorems.hex_28.hex_10.Thm_Formalism_MainNotions_G_GLWeightTheory_gl_derivation_lie_bracket
-- name    : Formalism.MainNotions.G.GLWeightTheory.gl_derivation_lie_bracket
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:36:43.970583+00:00
-- url     : https://prove2.me/theorems/2810b26d-0c03-57d8-bcd7-8aa62803cce5
-- title:
--   GLWeight Theory: gl derivation lie bracket
-- statement:
--   The GLWeight Theory construction uses the gl derivation lie bracket property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DerivationFinsetSumApply.lean#L50-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DerivationFinsetSumApply.lean#L50-L67

import Definitions.hex_00.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantIsotypicOrthogonal
import Definitions.hex_7e.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivationFinsetSumApply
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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.MainNotions.G.GLWeightTheory.gl_derivation_lie_bracket (LL : Letters ι) (S : Set ι) (a b c d : Fin n) :
    ⁅glDerivation K LL S a b, glDerivation K LL S c d⁆ =
      (if b = c then glDerivation K LL S a d else 0) - (if d = a then glDerivation K LL S c b else 0) := by sorry
