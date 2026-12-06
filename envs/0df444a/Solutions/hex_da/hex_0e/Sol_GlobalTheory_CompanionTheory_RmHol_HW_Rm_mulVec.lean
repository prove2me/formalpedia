-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RmHol.HW.Rm_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:32:10.056429+00:00
-- url     : https://prove2.me/submissions/1f109603-786d-4501-920d-893ab114eb21

import Mathlib
import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_f4.hex_0d.Def_Formalism_GelfandTransference_HadamardGelfand_Highest
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_33.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyLineUnit
import Definitions.hex_59.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivAtMulVec
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ca.hex_a1.Thm_GlobalTheory_CompanionTheory_RmHol_Rm_of_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.RmHol
open PositivityTheory.RgTw (Mat)
open Formalism.BasicNotions Formalism.GradedWeylDivisibility
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RmHol GlobalTheory.CompanionTheory.RmHol.HW
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RmHol.HW
theorem _root_.solution (lam : Fin n → ℤ) {x : Mat n} (h : IsUnit x.det) (v : nablaSq ℂ n (dw lam)) :
    Rm lam x *ᵥ ((wb lam).repr v : Jd n lam → ℂ) =
      ((wb lam).repr (GlobalTheory.Branching.sqRep ℂ n (dw lam) (Matrix.nonsingInvUnit x h) v) : Jd n lam → ℂ) := by
  rw [Rm_of_unit lam h]
  exact LinearMap.toMatrix_mulVec_repr _ _ _ _
end GlobalTheory.CompanionTheory.RmHol.HW
