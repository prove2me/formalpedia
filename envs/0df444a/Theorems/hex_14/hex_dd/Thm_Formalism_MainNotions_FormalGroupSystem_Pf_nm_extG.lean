-- Prove2me | Theorems.hex_14.hex_dd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_extG
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nm_extG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:51.420236+00:00
-- url     : https://prove2.me/theorems/14dd82f0-d623-5cd2-b25b-94d11da62819
-- title:
--   Pf: nm ext G
-- statement:
--   The Pf construction uses the nm ext G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmNEqZero.lean#L83-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NmNEqZero.lean#L83-L126

import Definitions.hex_b6.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RationalLowerBounds
import Definitions.hex_d9.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NmNEqZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open scoped Classical
variable {K : Type*} [Field K] {R : Subring K} {p : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nm_extG {K : Type} [Field K] (N : AbsoluteValue K ℝ) (hna : ∀ x y, N (x + y) ≤ max (N x) (N y)) (c : K)
    (hc : 1 < N c) :
    ∃ (K' : Type) (_ : NormedField K') (_ : Algebra K K'), IsUltrametricDist K' ∧ IsAlgClosed K' ∧
      ∀ x, ‖algebraMap K K' x‖ = N x := by sorry
