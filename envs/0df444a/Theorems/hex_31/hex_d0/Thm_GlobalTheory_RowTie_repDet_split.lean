-- Prove2me | Theorems.hex_31.hex_d0.Thm_GlobalTheory_RowTie_repDet_split
-- name    : GlobalTheory.RowTie.repDet_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:41:45.115396+00:00
-- url     : https://prove2.me/theorems/31d0c475-2593-5234-885b-82e8d99aae17
-- title:
--   Row Tie: rep Det split
-- statement:
--   The Row Tie construction uses the rep Det split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AutomorphicRepEqOfEqAtAlmostAllSplitPlaces.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AutomorphicRepEqOfEqAtAlmostAllSplitPlaces.lean#L23-L35

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_bc.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AutomorphicRepEqOfEqAtAlmostAllSplitPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain

theorem GlobalTheory.RowTie.repDet_split : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N)
    (i : N.Loc), GlobalTheory.RowTie.BCEx N A i → GlobalTheory.RowTie.SplitBC N A i → GlobalTheory.RowTie.RepOfLoc N A i →
    ∀ P P' : A.AV i, (∀ᶠ w in Filter.cofinite, IsSplitPl H w → A.locV i P w = A.locV i P' w) → P = P' := by sorry
