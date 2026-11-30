-- Prove2me | Theorems.hex_40.hex_8e.Thm_Formalism_MainNotions_flipOneThree_Pf_extO_tr
-- name    : Formalism.MainNotions.flipOneThree.Pf.extO_tr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:59:19.828729+00:00
-- url     : https://prove2.me/theorems/408e3782-9016-53a0-a115-c8fdb71944fd
-- title:
--   Pf: ext O tr
-- statement:
--   The Pf construction uses the ext O tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L144-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L144-L147

import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
import Definitions.hex_af.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsRingChange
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {R₁ R₂ : RS p n'} (I : RSIso R₁ R₂)

theorem Formalism.MainNotions.flipOneThree.Pf.extO_tr (s : ℕ) {k : ℕ} (L : Submodule R₁.W (Fin k → R₁.Qq)) :
    mapSub I.JO (extO R₁.O R₁.ι R₁.σ s L) = extO R₂.O R₂.ι R₂.σ s (mapSub I.JW L) := by sorry
