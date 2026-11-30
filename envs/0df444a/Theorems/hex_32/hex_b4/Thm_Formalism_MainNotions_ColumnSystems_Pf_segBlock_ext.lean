-- Prove2me | Theorems.hex_32.hex_b4.Thm_Formalism_MainNotions_ColumnSystems_Pf_segBlock_ext
-- name    : Formalism.MainNotions.ColumnSystems.Pf.segBlock_ext
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:06.094512+00:00
-- url     : https://prove2.me/theorems/32b41263-1f09-5047-b26e-f1346251eca3
-- title:
--   Pf: seg Block ext
-- statement:
--   The Pf construction uses the seg Block ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L199-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L199-L205

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
variable {s r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.segBlock_ext (b b' : SegBlock s r) (h1 : b.rz = b'.rz) (h2 : b.ry = b'.ry) (h3 : b.o = b'.o) (h4 : b.w = b'.w)
    (h5 : b.sg = b'.sg) (h6 : b.oPlus = b'.oPlus) : b = b' := by sorry
