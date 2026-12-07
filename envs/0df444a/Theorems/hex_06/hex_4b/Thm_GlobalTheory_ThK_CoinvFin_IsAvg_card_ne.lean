-- Prove2me | Theorems.hex_06.hex_4b.Thm_GlobalTheory_ThK_CoinvFin_IsAvg_card_ne
-- name    : GlobalTheory.ThK.CoinvFin.IsAvg.card_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:34:47.099616+00:00
-- url     : https://prove2.me/theorems/064bab81-1877-5280-b0ca-5868e2dd161a
-- title:
--   Is Avg: card ne
-- statement:
--   The Is Avg construction uses the card ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimensional.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimensional.lean#L19-L20

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensional
import Theorems.hex_f5.hex_f2.Thm_Formalism_DivisionValues_exponent_index_lattice_card_ne
import Theorems.hex_53.hex_2e.Thm_Formalism_L2_DIV_LiftTest_card_ne
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology GlobalTheory.PRep
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CoinvFin
variable {G : Type} [Group G]

theorem GlobalTheory.ThK.CoinvFin.IsAvg.card_ne {K K' : Subgroup G} {t : Finset G} (h : IsAvg K K' t) : (t.card : ℂ) ≠ 0 := by sorry
