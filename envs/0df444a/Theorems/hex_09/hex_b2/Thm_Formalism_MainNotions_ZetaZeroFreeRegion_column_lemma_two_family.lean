-- Prove2me | Theorems.hex_09.hex_b2.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_column_lemma_two_family
-- name    : Formalism.MainNotions.ZetaZeroFreeRegion.column_lemma_two_family
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:10:23.070976+00:00
-- url     : https://prove2.me/theorems/09b293ac-ed5f-5f78-b92a-8ca20c5f317c
-- title:
--   Zeta Zero Free Region: column lemma two family
-- statement:
--   The Zeta Zero Free Region construction uses the column lemma two family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L27-L32

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.ZetaZeroFreeRegion.column_lemma_two_family (Fm : DFamP) (ε0 C₄ C₅ : ℝ)
    (h : ∀ ε h0 h1, UnusedSlot33.ConclusionOnFamily (Fm ε h0 h1) C₄ C₅) : ZetaZeroFreeRegion.FamilyLemmaOneTwo Fm ε0 := by sorry
