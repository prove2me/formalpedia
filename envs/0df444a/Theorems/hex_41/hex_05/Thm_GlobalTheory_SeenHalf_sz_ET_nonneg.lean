-- Prove2me | Theorems.hex_41.hex_05.Thm_GlobalTheory_SeenHalf_sz_ET_nonneg
-- name    : GlobalTheory.SeenHalf.sz_ET_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:48:39.866783+00:00
-- url     : https://prove2.me/theorems/410536ce-c017-597f-8828-944fb910db20
-- title:
--   Seen Half: sz ET nonneg
-- statement:
--   The Seen Half construction uses the sz ET nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VAddNonnegOfIsIntegral.lean#L51-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VAddNonnegOfIsIntegral.lean#L51-L63

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_c2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotDvdTrace
import Definitions.hex_d2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VAddNonnegOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory GlobalTheory.SeenHalf
variable {D : D7}

theorem GlobalTheory.SeenHalf.sz_ET_nonneg (D : D7) (u : D.what₂.Word) (w : D.what₂.places.Pl) :
    0 ≤ SizeData₂.sz w (Formalism.MainNotions.product_first_zeroth_parts.ET D u w) := by sorry
