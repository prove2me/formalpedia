-- Prove2me | Theorems.hex_25.hex_70.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_RSIso_h_s_cf18ca98c1e9
-- name    : P2M_Formalism_MainNotions_flipOneThree_Pf_RSIso_h_s_cf18ca98c1e9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:05:15.428789+00:00
-- url     : https://prove2.me/theorems/25701df6-0961-5648-8454-e61a1ddb072d
-- title:
--   P2 M Formalism Main Notions flip One Three Pf RSIso h s cf18ca98c1e9: P2 M Formalism Main Notions flip One Three Pf RSIso h s cf18ca98c1e9
-- statement:
--   The P2 M Formalism Main Notions flip One Three Pf RSIso h s cf18ca98c1e9 construction uses the P2 M Formalism Main Notions flip One Three Pf RSIso h s cf18ca98c1e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L114-L120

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

theorem P2M_Formalism_MainNotions_flipOneThree_Pf_RSIso_h_s_cf18ca98c1e9 (s : ℕ) (x : R₁.Qq) : I.φQ ((R₁.σ ^ s) x) = (R₂.σ ^ s) (I.φQ x) := by sorry

alias «Formalism».«MainNotions».«flipOneThree».«Pf».«RSIso».«hσs» := P2M_Formalism_MainNotions_flipOneThree_Pf_RSIso_h_s_cf18ca98c1e9
