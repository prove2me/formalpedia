-- Prove2me | solution 1 for GlobalTheory.FockCompare.Chart.continuous_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:35:09.776073+00:00
-- url     : https://prove2.me/submissions/540527c2-1505-4478-b4ef-f200b553cd0d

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
theorem _root_.solution (h : Chart θ σ) (V W : HSp D) : Continuous (iotaW σ V W) :=
  continuous_pi fun i => continuous_pi fun j => h.cont.comp (continuous_pi fun τ =>
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply τ)))
end Chart
end GlobalTheory.FockCompare
