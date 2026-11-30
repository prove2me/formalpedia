-- Prove2me | Theorems.hex_18.hex_21.Thm_Formalism_MainNotions_flipOneThree_Pf_extO_RS
-- name    : Formalism.MainNotions.flipOneThree.Pf.extO_RS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:59:27.995767+00:00
-- url     : https://prove2.me/theorems/18213d2e-5872-50e6-8297-e4c9ddb548a1
-- title:
--   Pf: ext O RS
-- statement:
--   The Pf construction uses the ext O RS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/EdgeLatRS.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/EdgeLatRS.lean#L77-L79

import Definitions.hex_7b.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorBoundOfOrderBound
import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} (R : RS p n') {m : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.extO_RS (s : ℕ) {k : ℕ} (g : Matrix (Fin k) (Fin k) R.Qq) :
    extO R.O R.ι R.σ s (colSpan R.W g) = colSpan R.O (la_tw R.ι R.σ s g) := by sorry
