-- Prove2me | Theorems.hex_2e.hex_a4.Thm_Formalism_MainNotions_flipOneThree_Pf_nLeD
-- name    : Formalism.MainNotions.flipOneThree.Pf.nLeD
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:03:04.183169+00:00
-- url     : https://prove2.me/theorems/2ea4bb6a-11d3-5ebc-af5d-2afdd863d98d
-- title:
--   Pf: n Le D
-- statement:
--   The Pf construction uses the n Le D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/NLeDAll.lean#L175-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/NLeDAll.lean#L175-L179

import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
import Definitions.hex_76.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NLeDAll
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.nLeD {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) (hDom : IsDominant lam0)
    (t c n : ℕ) (D : ℝ) (hD0 : 0 ≤ D) (hDc : 2 * D < c) (e : Edge R.W R.Qq (m + 1)) (he : IsEdge p n' 1 e)
    (hfac : FactorsLE p (be (Kf := R.Kf) p 1 lam0) (CCL R lam0 t c e) (Re' p R.ι R.σ R.w 1 lam0 e) n D) :
    (n : ℝ) ≤ dL R lam0 := by sorry
