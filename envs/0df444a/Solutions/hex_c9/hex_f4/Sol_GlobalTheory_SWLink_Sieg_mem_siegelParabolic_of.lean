-- Prove2me | solution 1 for GlobalTheory.SWLink.Sieg.mem_siegelParabolic_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:04:39.707951+00:00
-- url     : https://prove2.me/submissions/5f634109-7787-4f66-8eee-e3778b238aea

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_fb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelParabolicChartLeviBlock
import Theorems.hex_fc.hex_3a.Thm_GlobalTheory_SWLink_Sieg_mulVec_upper
import Theorems.hex_27.hex_49.Thm_GlobalTheory_SWLink_Sieg_mem_upperHalf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
open GlobalTheory GlobalTheory.SWLink GlobalTheory.SWLink.Sieg
variable {D : D7} {n : ℕ}
namespace GlobalTheory.SWLink.Sieg
theorem _root_.solution {g : StdUnn.G D n} (h : blkC (StdUnn.mat g) = 0) (h' : blkC (StdUnn.mat g⁻¹) = 0) :
    g ∈ StdUnn.P D n := by
  refine fun x => ⟨fun hx => mem_upperHalf.2 (mulVec_upper h x (mem_upperHalf.1 hx)), fun hx => ?_⟩
  have : (StdUnn.mat g⁻¹).mulVec ((StdUnn.mat g).mulVec x) ∈ StdUnn.upperHalf D n :=
    mem_upperHalf.2 (mulVec_upper h' _ (mem_upperHalf.1 hx))
  rwa [Matrix.mulVec_mulVec, show StdUnn.mat g⁻¹ * StdUnn.mat g = StdUnn.mat (g⁻¹ * g) from rfl, inv_mul_cancel,
    show StdUnn.mat (1 : StdUnn.G D n) = 1 from rfl, Matrix.one_mulVec] at this
end GlobalTheory.SWLink.Sieg
