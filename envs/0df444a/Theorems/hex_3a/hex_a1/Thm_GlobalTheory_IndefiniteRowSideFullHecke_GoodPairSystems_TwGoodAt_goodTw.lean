-- Prove2me | Theorems.hex_3a.hex_a1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodPairSystems_TwGoodAt_goodTw
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems.TwGoodAt.goodTw
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:06:23.403544+00:00
-- url     : https://prove2.me/theorems/3aa14412-f11d-54ba-ab59-edc3ca172170
-- title:
--   Tw Good At: good Tw
-- statement:
--   The Tw Good At construction uses the good Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/GoodPairSystems.lean#L114-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/GoodPairSystems.lean#L114-L121

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems
variable (D : D7)
variable {D}

theorem GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems.TwGoodAt.goodTw {c : NChoice D} {xd : ThData D} {N0 : D.ntw.Tw → ℕ} (h : TwGoodAt c xd N0)
    {w : D.what₂.places.Pl} (hw : Twisted D w) :
    ∃ S, IntegralHeckeForms.GoodTw D.nexp (BlochKatoReduction.bk0 D) (expDat xd) N0 (c.twI w) (((D.ntw.l (c.twI w) : ℝ) ^ 2)⁻¹) S ∅
      (c.Q w) (c.k' w) (BlochKatoReduction.Gen.psiAt (c.sd w) (c.psi' w)) := by sorry
