-- Prove2me | Theorems.hex_43.hex_d3.Thm_Formalism_MainNotions_flipOneThree_Pf_nLeD_all
-- name    : Formalism.MainNotions.flipOneThree.Pf.nLeD_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:02:04.031308+00:00
-- url     : https://prove2.me/theorems/43d37c58-c3b8-532b-adc4-d3902a33c4ba
-- title:
--   Pf: n Le D all
-- statement:
--   The Pf construction uses the n Le D all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/NLeDAll.lean#L9-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/NLeDAll.lean#L9-L112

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

theorem Formalism.MainNotions.flipOneThree.Pf.nLeD_all {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) (hDom : IsDominant lam0)
    (t c n : ℕ) (D : ℝ) (hD0 : 0 ≤ D) (hDc : 2 * D < c)
    (hfac : ∀ e, IsEdge p n' 1 e →
      FactorsLE p (be (Kf := R.Kf) p 1 lam0) (CCL R lam0 t c e) (Re' p R.ι R.σ R.w 1 lam0 e) n D) :
    (n : ℝ) ≤ dL R lam0 := by sorry
