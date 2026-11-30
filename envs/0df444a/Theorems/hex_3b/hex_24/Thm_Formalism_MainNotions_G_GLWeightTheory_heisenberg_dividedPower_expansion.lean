-- Prove2me | Theorems.hex_3b.hex_24.Thm_Formalism_MainNotions_G_GLWeightTheory_heisenberg_dividedPower_expansion
-- name    : Formalism.MainNotions.G.GLWeightTheory.heisenberg_dividedPower_expansion
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:36:44.477205+00:00
-- url     : https://prove2.me/theorems/3b24f3e9-16dc-59f3-ad91-27bfca3fead3
-- title:
--   GLWeight Theory: heisenberg divided Power expansion
-- statement:
--   The GLWeight Theory construction uses the heisenberg divided Power expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HeisenbergDividedPowerExpansion.lean#L93-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HeisenbergDividedPowerExpansion.lean#L93-L118

import Definitions.hex_fb.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_RestAOfHighestVectorIntegrality
import Definitions.hex_8d.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HeisenbergDividedPowerExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

theorem Formalism.MainNotions.G.GLWeightTheory.heisenberg_dividedPower_expansion {X Y Z : A} (hZ : X * Y = Y * X + Z) (hZY : Z * Y = Y * Z) (hZX : X * Z = Z * X) (k l : ℕ) :
    dividedPower K X k * dividedPower K Y l = ∑ j ∈ range (k + 1),
      if j ≤ l then dividedPower K Y (l - j) * dividedPower K Z j * dividedPower K X (k - j) else 0 := by sorry
