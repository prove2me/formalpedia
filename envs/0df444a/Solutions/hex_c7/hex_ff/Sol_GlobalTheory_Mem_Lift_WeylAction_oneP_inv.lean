-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.WeylAction.oneP_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:53:17.269581+00:00
-- url     : https://prove2.me/submissions/8a16b79b-01b7-466f-ae24-57e938c557a1

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_36.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPointStatement
import Definitions.hex_f9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCcrOperatorsThetaFunctionsStatement
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Theorems.hex_7e.hex_0a.Thm_GlobalTheory_Mem_Lift_oneP_add
import Theorems.hex_9f.hex_76.Thm_GlobalTheory_Mem_Lift_oneP_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift GlobalTheory.Mem.Lift.WeylAction
open GlobalTheory.RealWeil
variable {D : D7} {θ : InfF D}
namespace GlobalTheory.Mem.Lift.WeylAction
theorem _root_.solution (hθ : IsInfFam θ) {V : HSp D} {τ : D.what₂.Tau} {X : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hX : X ∈ lieAt V τ) (t : ℝ) : (oneP θ V τ X t)⁻¹ = oneP θ V τ (-X) t := by
  have : oneP θ V τ (-X) t = oneP θ V τ X (-t) := by
    unfold oneP
    rw [smul_neg, neg_smul]
  rw [this]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← oneP_add hθ hX, add_neg_cancel, oneP_zero hθ]
end GlobalTheory.Mem.Lift.WeylAction
