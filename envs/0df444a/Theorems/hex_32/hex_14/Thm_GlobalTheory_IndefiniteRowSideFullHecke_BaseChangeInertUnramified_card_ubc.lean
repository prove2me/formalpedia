-- Prove2me | Theorems.hex_32.hex_14.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BaseChangeInertUnramified_card_ubc
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeInertUnramified.card_ubc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:39:31.781367+00:00
-- url     : https://prove2.me/theorems/321483e8-4951-53f2-b765-49928047c6f1
-- title:
--   Base Change Inert Unramified: card ubc
-- statement:
--   The Base Change Inert Unramified construction uses the card ubc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BaseChangeInertUnramified.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BaseChangeInertUnramified.lean#L76-L82

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeInertUnramified
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N

theorem GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeInertUnramified.card_ubc (n : ℕ) (α : Multiset ℂ) (h : Multiset.card α = n / 2) : Multiset.card (ubc n α) = n := by sorry
