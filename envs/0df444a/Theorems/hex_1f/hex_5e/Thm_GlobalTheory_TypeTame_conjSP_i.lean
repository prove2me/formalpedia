-- Prove2me | Theorems.hex_1f.hex_5e.Thm_GlobalTheory_TypeTame_conjSP_i
-- name    : GlobalTheory.TypeTame.conjSP_i
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:27:53.648793+00:00
-- url     : https://prove2.me/theorems/1f5e7ac2-6b9e-5030-b0be-e1ca70fea9f9
-- title:
--   Type Tame: conj SP i
-- statement:
--   The Type Tame construction uses the conj SP i property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConjSPV.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConjSPV.lean#L11-L12

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_21.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjSPV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open GlobalTheory GlobalTheory.TypeTame

theorem GlobalTheory.TypeTame.conjSP_i {L : Type} [Field L] [NumberField L] [IsCMField L] (s : SplitPlace L) (x : L) :
    (conjSP s).i x = s.i (IsCMField.complexConj L x) := by sorry
