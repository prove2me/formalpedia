-- Prove2me | solution 1 for GlobalTheory.FinPl.sec_mul_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T17:39:33.820425+00:00
-- url     : https://prove2.me/submissions/934347f3-8165-453a-9748-3f00fabf99fa

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_1d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFramePropertiesStatement
import Definitions.hex_18.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSmulOfMemFlagSubOne
import Definitions.hex_5e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmulGluedLatticeFirstPositionCasesStatement
import Definitions.hex_bd.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedSplitPlaceLineCoordinateIntegralStatement
import Definitions.hex_3b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthogonalEmbeddingSplitPlaceBlockDiagonalStatement
import Definitions.hex_23.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThreeOrbitsGluedCoreAtPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
open GlobalTheory.RootEx (embX)
open GlobalTheory GlobalTheory.FinPl
namespace GlobalTheory.FinPl
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {D : D7}
    (p : SplitPt D k) (a : AE D) (u : k) : p.sec (p.pr a * u) = a * p.sec u := by
  have h1 : p.sec (p.pr a * u) = p.sec (p.pr (a * p.sec u)) := by rw [map_mul p.pr, p.pr_sec]
  have h2 : p.e * p.sec u = p.sec u := by rw [← p.sec_pr, p.pr_sec]
  rw [h1, p.sec_pr, mul_left_comm, h2]
end GlobalTheory.FinPl
