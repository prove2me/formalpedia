-- Prove2me | Theorems.hex_16.hex_0e.Thm_Formalism_L2_G_Cmp_mRatSpan_of
-- name    : Formalism.L2.G.Cmp.mRatSpan_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:24:19.134495+00:00
-- url     : https://prove2.me/theorems/160e07c1-0341-5b57-ba2f-c8a726db6371
-- title:
--   Cmp: m Rat Span of
-- statement:
--   The Cmp construction uses the m Rat Span of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MRatSpanOf.lean#L31-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MRatSpanOf.lean#L31-L66

import Definitions.hex_36.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanRec
import Definitions.hex_80.hex_4f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} (G : GAtP p) {LL : Type} [Field LL] (e : LL →+* G.Kf)

theorem Formalism.L2.G.Cmp.mRatSpan_of (h1 : G.TrivStab) (h2 : G.FinClasses) (hE : EquivSys G G.P.HtupW) (hA : RatActG G e)
    (hH : HRat G e) : MRatSpan G.P G.comp e G.M := by sorry
