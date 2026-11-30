-- Prove2me | Theorems.hex_33.hex_7f.Thm_Formalism_MainNotions_flipOneThree_Pf_CCL_other
-- name    : Formalism.MainNotions.flipOneThree.Pf.CCL_other
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:03:00.988161+00:00
-- url     : https://prove2.me/theorems/337f22fe-2a4d-5e31-9928-a022c3b522a7
-- title:
--   Pf: CCL other
-- statement:
--   The Pf construction uses the CCL other property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoLowerBoundOfEdgeCount.lean#L145-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoLowerBoundOfEdgeCount.lean#L145-L152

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

theorem Formalism.MainNotions.flipOneThree.Pf.CCL_other (t c : ℕ) (e e' : Edge R.W R.Qq (m + 1)) (he' : IsEdge p n' 1 e') (hs : e'.src = e.src)
    (hne : e' ≠ e) {x : Vsp R.Kf lam0} (hx : x ∈ CCL R lam0 t c e) :
    x ∈ scale (algebraMap R.O R.Kf R.w ^ (c : ℤ)) (Re p R.ι R.σ R.w 1 lam0 e') := by sorry
