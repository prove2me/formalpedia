-- Prove2me | Theorems.hex_38.hex_0e.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_exp_nd_c3fd0993e0e6
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_exp_nd_c3fd0993e0e6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:02:36.8803+00:00
-- url     : https://prove2.me/theorems/380e1ea6-d76b-5340-aa64-1b00e0527b89
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows exp nd c3fd0993e0e6: P2 M Formalism Main Notions Bridge Lemma  rows exp nd c3fd0993e0e6
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows exp nd c3fd0993e0e6 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows exp nd c3fd0993e0e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDn.lean#L11-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDn.lean#L11-L52

import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_exp_nd_c3fd0993e0e6 {m f s r c mx cf C : ℝ} (hm : m = 2 * r + 2) (hr : 0 ≤ r) (hf : 1 ≤ f) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hmx : 0 ≤ mx) (hcf : cf ≤ m) (hC : 4 + (c ^ 2 + 2 * mx) * (6 * c + 2) ≤ C ^ 2) :
    1 + 12 * f * (r + 1) ^ 2 + (c ^ 2 * m ^ 3 * f + 4 * (mx * m ^ 2 * f * (r + 1))) *
        (2 * (c * (s + m) * m + c * cf) + 2 * (c * r ^ 2) + 6 * (r + 1) ^ 2) ≤
      C * m ^ 2 * f * (C * (s + m) * m ^ 2) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_exp_nd» := P2M_Formalism_MainNotions_BridgeLemma__rows_exp_nd_c3fd0993e0e6
