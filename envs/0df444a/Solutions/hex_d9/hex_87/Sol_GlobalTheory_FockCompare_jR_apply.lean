-- Prove2me | solution 1 for GlobalTheory.FockCompare.jR_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:04:51.228559+00:00
-- url     : https://prove2.me/submissions/26177ddd-0ead-477b-aa01-b8d250ff99b1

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
namespace GlobalTheory.FockCompare
theorem _root_.solution (V W : HSp D) (s : InvFam V) (s' : InvFam W) (x : RW V W) (τ : D.what₂.Tau) :
    jR V W s s' x τ = jAt V W τ (s τ) (s' τ) (x τ) := rfl
end GlobalTheory.FockCompare
