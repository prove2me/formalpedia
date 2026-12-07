-- Prove2me | solution 1 for GlobalTheory.ThKTorus.IntegralOfAdic.evFin_tAd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:50:46.900469+00:00
-- url     : https://prove2.me/submissions/eecb8c19-4002-48cb-93f2-d127016fe645

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_5e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockScaledIntegralOfLocal
import Theorems.hex_fd.hex_66.Thm_GlobalTheory_ThKTorus_IntegralOfAdic_evFin_realAd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
open GlobalTheory GlobalTheory.ThKTorus GlobalTheory.ThKTorus.IntegralOfAdic
namespace GlobalTheory.ThKTorus.IntegralOfAdic
theorem _root_.solution (F : Type) [Field F] [NumberField F] (v : Pl F) (s : ℝ) :
    evFin F v (tAd F s) = 1 := by
  rw [tAd, map_add, evFin_realAd, map_one, add_zero]
end GlobalTheory.ThKTorus.IntegralOfAdic
