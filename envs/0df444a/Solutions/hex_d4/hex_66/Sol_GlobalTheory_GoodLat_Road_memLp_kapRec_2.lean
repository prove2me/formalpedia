-- Prove2me | solution 2 for GlobalTheory.GoodLat.Road.memLp_kapRec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:54:06.863479+00:00
-- url     : https://prove2.me/submissions/8e26f851-16cc-4274-bb60-61a9d98243e1

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
import Theorems.hex_cf.hex_0f.Thm_GlobalTheory_GoodLat_Road_muQ1_congr_datum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Road
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice
namespace GlobalTheory.GoodLat.Road
theorem _root_.solution {D : D7} {V : TH.HSp D} {φ : AutQ (D := D) V → ℂ}
    (h : MeasureTheory.MemLp φ 2 (muQ1 (D := D) V)) : MeasureTheory.MemLp φ 2 (muQ1 (D := kapRec D) V) :=
  (congrArg (fun μ : MeasureTheory.Measure (AutQ (D := D) V) => MeasureTheory.MemLp φ 2 μ) (muQ1_congr_datum D V)).mpr h
end GlobalTheory.GoodLat.Road
