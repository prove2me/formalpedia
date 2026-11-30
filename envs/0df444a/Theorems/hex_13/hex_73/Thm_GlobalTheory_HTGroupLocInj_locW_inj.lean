-- Prove2me | Theorems.hex_13.hex_73.Thm_GlobalTheory_HTGroupLocInj_locW_inj
-- name    : GlobalTheory.HTGroupLocInj.locW_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:48:08.528144+00:00
-- url     : https://prove2.me/theorems/137378bb-df53-52de-a99b-56c041c22f7b
-- title:
--   HTGroup Loc Inj: loc W inj
-- statement:
--   The HTGroup Loc Inj construction uses the loc W inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMapInjectivity.lean#L65-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalMapInjectivity.lean#L65-L132

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_33.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSigmaLiftW
import Definitions.hex_cf.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicTensorNumberFieldIsReduced
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMapInjectivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LKMid GlobalTheory.LKTrip GlobalTheory.LKRes
open scoped TensorProduct
open GlobalTheory GlobalTheory.HTGroupLocInj
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)

theorem GlobalTheory.HTGroupLocInj.locW_inj (x : ℚ_[p] ⊗[ℚ] G.C) (h1 : ∀ i, G.locW i x = 0)
    (h2 : ∀ i, G.locW i (starT G.star ℚ_[p] x).unop = 0) : x = 0 := by sorry
