-- Prove2me | solution 1 for GlobalTheory.CoreFrameLat.qB_iB_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:51:08.874244+00:00
-- url     : https://prove2.me/submissions/4a1f9769-25ed-4219-8d4b-dbeb4451f678

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_a9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthDecSumLatticeSelfDual
import Definitions.hex_c4.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLocalModelSliceSourceLine
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RatMulVecSec
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CoreFrameLat
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CoreFrameLat
theorem _root_.solution (p : GlobalTheory.LocMod.Place D k) {ρ : ℕ} (B : BesLev D ρ) :
    B.o.qB.map (GlobalTheory.SliceModel.prH p) * B.o.iB.map (GlobalTheory.SliceModel.prH p) = 1 := by
  rw [← Matrix.map_mul, B.o.qB_iB, Matrix.map_one _ (map_zero _) (map_one _)]
end GlobalTheory.CoreFrameLat
