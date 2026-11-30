-- Prove2me | Theorems.hex_45.hex_bb.Thm_P2M_Formalism_MainNotions_BridgeLemma__corank_one_numeric_ineq_e7f6e4e9a32b
-- name    : P2M_Formalism_MainNotions_BridgeLemma__corank_one_numeric_ineq_e7f6e4e9a32b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:28:21.723251+00:00
-- url     : https://prove2.me/theorems/45bb281a-2222-5250-a73a-f8755468820a
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  corank one numeric ineq e7f6e4e9a32b: P2 M Formalism Main Notions Bridge Lemma  corank one numeric ineq e7f6e4e9a32b
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  corank one numeric ineq e7f6e4e9a32b construction uses the P2 M Formalism Main Notions Bridge Lemma  corank one numeric ineq e7f6e4e9a32b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneE.lean#L12-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneE.lean#L12-L51

import Definitions.hex_a0.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneD
import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
import Definitions.hex_ce.hex_be.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneE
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

theorem P2M_Formalism_MainNotions_BridgeLemma__corank_one_numeric_ineq_e7f6e4e9a32b {f r k : ℕ} {b pe cr c C δ C0 Γ Ex Yc Yt rD EC eH : ℝ} (hb : 2 ≤ b) (hf : 1 ≤ f) (hc : 0 ≤ c)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (hC0 : 1 ≤ C0) (hΓ : 0 ≤ Γ) (hEx : 0 ≤ Ex) (hrD : 0 ≤ rD) (hY0 : 0 ≤ Yc) (hY : Yc ≤ Yt)
    (h2 : 2 * Real.sqrt (2 * C0) * c ≤ C) (hΓE : Γ * Ex ≤ EC)
    (hexp : 1 + 12 * (f : ℝ) * ((r : ℝ) + 1) ^ 2 + pe * (2 * (2 * cr) + 2 * cr + 6 * ((r : ℝ) + 1) ^ 2) ≤ eH) :
    2 * ((c ^ f * (((b ^ pe) ^ cr) ^ 2 * ((b ^ pe) ^ cr) ^ 2 * ((b ^ pe) ^ cr) ^ 2) * Γ * Ex * ((1 + δ) * rD) *
        Real.sqrt (2 * C0 * Γ ^ 2 * (Yc ^ f) ^ k)) * ((41 ^ f * (b ^ pe) ^ 3) ^ ((r + 1) ^ 2)) ^ 2) ≤
      (C ^ f * b ^ eH * Γ * EC * Real.sqrt (Yt ^ (k * f))) * rD := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«corank_one_numeric_ineq» := P2M_Formalism_MainNotions_BridgeLemma__corank_one_numeric_ineq_e7f6e4e9a32b
