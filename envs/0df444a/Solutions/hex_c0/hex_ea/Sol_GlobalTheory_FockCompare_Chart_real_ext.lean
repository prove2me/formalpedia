-- Prove2me | solution 1 for GlobalTheory.FockCompare.Chart.real_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:34:46.20418+00:00
-- url     : https://prove2.me/submissions/689ebaad-8b24-4fb5-baea-8a809876b595

import Mathlib
import Definitions.hex_57.hex_16.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedKfin
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_47.hex_64.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FockOrthogonalDecomposition
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff ComplexOrder
open GlobalTheory GlobalTheory.FockCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
variable {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
namespace GlobalTheory.FockCompare
namespace Chart
theorem _root_.solution (h : Chart θ σ) {V W : HSp D} {x y : WA V W} (hx : IsRealW V W x) (hy : IsRealW V W y)
    (e : piW θ V W x = piW θ V W y) : x = y := by
  ext i j
  rw [← sub_eq_zero]
  refine h.ext _ ?_ fun τ => ?_
  · have h1 : finPart D (x i j) = 0 := congrFun (congrFun hx i) j
    have h2 : finPart D (y i j) = 0 := congrFun (congrFun hy i) j
    rw [RingHom.map_sub, h1, h2, sub_zero]
  · have : θ τ (infPart D (x i j)) = θ τ (infPart D (y i j)) := congrFun (congrFun (congrFun e τ) i) j
    rw [RingHom.map_sub, RingHom.map_sub, this, sub_self]
end Chart
end GlobalTheory.FockCompare
