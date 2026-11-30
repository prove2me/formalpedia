-- Prove2me | Theorems.hex_45.hex_3e.Thm_Formalism_MainNotions_G_ExtremalProjector_tens_single_wt
-- name    : Formalism.MainNotions.G.ExtremalProjector.tens_single_wt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:55:39.44604+00:00
-- url     : https://prove2.me/theorems/453e9cf7-9977-5871-8cd1-4d314568d673
-- title:
--   Extremal Projector: tens single wt
-- statement:
--   The Extremal Projector construction uses the tens single wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean#L140-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean#L140-L159

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_2a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestTruncOfNil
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.ExtremalProjector.tens_single_wt (E : GLOps n K V) (ν : Fin n → ℤ) (i : Fin n) (x : V) (hx : x ∈ weightSp E ν) :
    (Pi.single i x : Fin n → V) ∈ weightSp (tensOps E) (ν + Pi.single i 1) := by sorry
