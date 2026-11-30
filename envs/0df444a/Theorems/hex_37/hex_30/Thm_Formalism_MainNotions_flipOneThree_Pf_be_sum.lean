-- Prove2me | Theorems.hex_37.hex_30.Thm_Formalism_MainNotions_flipOneThree_Pf_be_sum
-- name    : Formalism.MainNotions.flipOneThree.Pf.be_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:03:10.420344+00:00
-- url     : https://prove2.me/theorems/3730765f-23d6-5ac5-8a4c-c6e546deefb1
-- title:
--   Pf: be sum
-- statement:
--   The Pf construction uses the be sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoLowerBoundOfEdgeCount.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoLowerBoundOfEdgeCount.lean#L64-L70

import Definitions.hex_a4.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsUnitDetOfOneAdd
import Definitions.hex_33.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundOfEdgeCount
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)

theorem Formalism.MainNotions.flipOneThree.Pf.be_sum (F : Vsp R.Kf lam0) {ι : Type*} (s : Finset ι) (c : ι → R.O)
    (G : ι → Module.Dual R.Kf (Vsp R.Kf lam0)) :
    be p 1 lam0 F (∑ l ∈ s, c l • G l) = ∑ l ∈ s, be p 1 lam0 F (G l) * algebraMap R.O R.Kf (c l) := by sorry
