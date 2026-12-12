-- Prove2me | Theorems.hex_07.hex_ec.Thm_GlobalTheory_CycAwayQProj_finiteType_closure
-- name    : GlobalTheory.CycAwayQProj.finiteType_closure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:52:21.936301+00:00
-- url     : https://prove2.me/theorems/07ec9c1e-f65c-5a68-b682-a92cc74c6356
-- title:
--   Cyc Away QProj: finite Type closure
-- statement:
--   The Cyc Away QProj construction uses the finite Type closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsQuasiProjectiveOfFiniteOverCyclotomicAwayPullb.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsQuasiProjectiveOfFiniteOverCyclotomicAwayPullb.lean#L11-L19

import Mathlib
import Definitions.hex_e2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToSiegAmple
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverIffLocallyOfFiniteTypeAndExistsIsAmpl
import Definitions.hex_90.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQuasiProjectiveOfFiniteOverCyclotomicAwayPullb
import Theorems.hex_5a.hex_12.Thm_GlobalTheory_GoodRedUnitBall_finiteType_closure
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor
open GlobalTheory GlobalTheory.CycAwayQProj

theorem GlobalTheory.CycAwayQProj.finiteType_closure {K : Type} [CommRing K] {s : Set K} (hs : s.Finite) :
    (Int.castRingHom (Subring.closure s)).FiniteType := by sorry
