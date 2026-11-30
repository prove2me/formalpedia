-- Prove2me | Theorems.hex_0d.hex_24.Thm_Formalism_MainNotions_PlaneGram_br_exists_v
-- name    : Formalism.MainNotions.PlaneGram.br_exists_v
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:33:16.962264+00:00
-- url     : https://prove2.me/theorems/0d248239-ff1c-5c21-939d-db14880bdf7b
-- title:
--   Plane Gram: br exists v
-- statement:
--   The Plane Gram construction uses the br exists v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L217-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L217-L223

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G
variable {K : Type} [Field K] (v : AddValuation K (WithTop ℚ))

theorem Formalism.MainNotions.PlaneGram.br_exists_v {p : ℕ} (hvp : v (p : K) = 1) (N : ℤ) : ∃ c : K, v c = (((N : ℤ) : ℚ) : WithTop ℚ) := by sorry
