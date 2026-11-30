-- Prove2me | Theorems.hex_34.hex_d8.Thm_Formalism_MainNotions_placeRankTwoOne_TT_le_nat
-- name    : Formalism.MainNotions.placeRankTwoOne.TT_le_nat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:11:05.457808+00:00
-- url     : https://prove2.me/theorems/34d84986-c4d8-4882-aa75-4a5c516a2a91
-- title:
--   place Rank Two One: TT le nat
-- statement:
--   The place Rank Two One construction uses the TT le nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PlaceRankTwoOne.lean#L177-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PlaceRankTwoOne.lean#L177-L180

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.placeRankTwoOne
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (D : D7) (large₂ : SizeData₂ D) (X : DivX D) (Lc : Loc D X)

theorem Formalism.MainNotions.placeRankTwoOne.TT_le_nat (CP AP : ℝ) (n : ℕ)
    (h : PP D large₂ CP AP ^ 2 * (dimY D : ℝ) ^ 2 * (D.R.k : ℝ) / (D.R.m : ℝ) ≤ (n : ℝ)) : TT D large₂ CP AP ≤ (n : ℝ) := by sorry
