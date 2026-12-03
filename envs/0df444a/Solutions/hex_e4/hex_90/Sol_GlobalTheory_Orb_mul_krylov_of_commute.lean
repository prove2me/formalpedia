-- Prove2me | solution 1 for GlobalTheory.Orb.mul_krylov_of_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:02:10.690678+00:00
-- url     : https://prove2.me/submissions/d2b49671-a581-4b0a-9690-708958c9bba7

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {A : Type} [CommRing A] {r : ℕ}
namespace GlobalTheory.Orb
theorem _root_.solution {M N : Matrix (Fin r) (Fin r) A} (h : Commute N M) (v : Fin r → A) :
    N * krylov M v = krylov M (N *ᵥ v) := by
  ext i j
  have : (N * krylov M v) i j = (N *ᵥ ((M ^ (j : ℕ)) *ᵥ v)) i := rfl
  rw [this, mulVec_mulVec, (h.pow_right j).eq, ← mulVec_mulVec]; rfl
end GlobalTheory.Orb
