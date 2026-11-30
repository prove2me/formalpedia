-- Prove2me | Theorems.hex_2d.hex_25.Thm_Formalism_BasicNotions_FBC_length_congr
-- name    : Formalism.BasicNotions.FBC.length_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:30:48.03953+00:00
-- url     : https://prove2.me/theorems/2d259b2b-a595-5f1e-8ac0-59688ff2719d
-- title:
--   FBC: length congr
-- statement:
--   The FBC construction uses the length congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1029-L1033
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1029-L1033

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions

theorem Formalism.BasicNotions.FBC.length_congr {O W : Type*} [CommRing O] [AddCommGroup W] [Module O W] {P₁ P₁' P₂ P₂' : Submodule O W}
    (h₁ : P₁ = P₁') (h₂ : P₂ = P₂') :
    Module.length O (↥P₁ ⧸ P₂.comap P₁.subtype) = Module.length O (↥P₁' ⧸ P₂'.comap P₁'.subtype) := by sorry
