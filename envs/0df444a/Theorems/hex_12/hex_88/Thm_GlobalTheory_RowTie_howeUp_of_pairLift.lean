-- Prove2me | Theorems.hex_12.hex_88.Thm_GlobalTheory_RowTie_howeUp_of_pairLift
-- name    : GlobalTheory.RowTie.howeUp_of_pairLift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:42:24.095127+00:00
-- url     : https://prove2.me/theorems/1288a0f6-9f2b-553d-87f8-e1c86658f419
-- title:
--   Row Tie: howe Up of pair Lift
-- statement:
--   The Row Tie construction uses the howe Up of pair Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HoweDualityUpwardOfLocalThetaSplitPlaces.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HoweDualityUpwardOfLocalThetaSplitPlaces.lean#L8-L13

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AutomorphicRepEqOfEqAtAlmostAllSplitPlacesStatement
import Definitions.hex_20.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityUpwardOfLocalThetaSplitPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.RowTie

theorem GlobalTheory.RowTie.howeUp_of_pairLift : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N)
    (i : N.Loc), GlobalTheory.RowTie.PairLift N A i → GlobalTheory.RowTie.BCEx N A i → GlobalTheory.RowTie.SplitBC N A i →
    GlobalTheory.RowTie.RepOfLoc N A i → GlobalTheory.ThetaExh.HoweUp N A i := by sorry
