-- Prove2me | solution 1 for GlobalTheory.CycAwayQProj.finiteType_cycAway
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:24:27.213384+00:00
-- url     : https://prove2.me/submissions/e468c40c-d20e-4e5b-ac37-5639d96e590b

import Mathlib
import Definitions.hex_e2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToSiegAmple
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverIffLocallyOfFiniteTypeAndExistsIsAmpl
import Definitions.hex_90.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQuasiProjectiveOfFiniteOverCyclotomicAwayPullb
import Theorems.hex_07.hex_ec.Thm_GlobalTheory_CycAwayQProj_finiteType_closure
import Theorems.hex_5a.hex_12.Thm_GlobalTheory_GoodRedUnitBall_finiteType_closure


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
namespace GlobalTheory.CycAwayQProj
theorem _root_.solution (M : ℕ) : (Int.castRingHom (cycAway M)).FiniteType :=
  finiteType_closure (Set.toFinite _)
end GlobalTheory.CycAwayQProj
