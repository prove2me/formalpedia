-- Prove2me | Theorems.hex_2c.hex_f4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sum_tail
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.sum_tail
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:26:33.943289+00:00
-- url     : https://prove2.me/theorems/2cf48e91-e844-524a-b585-7e29a9ba53c1
-- title:
--   Pf: sum tail
-- statement:
--   The Pf construction uses the sum tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L41-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L41-L63

import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_4d.hex_78.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremCIiiMulti
import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' k1 : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.sum_tail (lam0 : Fin n' → Fin (k1 + 1) → ℤ) (s : Fin n') (r : ℕ) (hr : r ≤ k1 + 1) :
    ∑ i : Fin (k1 + 1) with i.val < r, lam0 s i.rev = ∑ a ∈ Icc (k1 + 1 + 1 - r) (k1 + 1), lamI lam0 s a := by sorry
