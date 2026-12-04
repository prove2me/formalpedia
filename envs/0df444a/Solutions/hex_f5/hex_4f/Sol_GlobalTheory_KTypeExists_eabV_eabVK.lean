-- Prove2me | solution 1 for GlobalTheory.KTypeExists.eabV_eabVK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:41:24.55304+00:00
-- url     : https://prove2.me/submissions/3dae1c4c-69b2-4dcb-b1e7-0e1534d7496f

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_10.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDerivedActionFiniteDimUnitaryRep
import Definitions.hex_f9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightCompactDominanceOfMemHighestWeightSpan
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
import Theorems.hex_5d.hex_63.Thm_GlobalTheory_KTypeExists_cpart_inK
import Theorems.hex_8f.hex_4d.Thm_GlobalTheory_KTypeExists_rdV_one_of_eqK
import Theorems.hex_e8.hex_c6.Thm_GlobalTheory_KTypeExists_eabV_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.KTypeExists
open Formalism.REAL GlobalTheory.UnitaryDerived GlobalTheory.UnitaryHighestWeight
variable {n : ℕ} {ε : Fin n → Bool} {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
  {F : Matrix (Fin n) (Fin n) ℂ → B}
namespace GlobalTheory.KTypeExists
theorem _root_.solution (hs : SmoothOnGV ε F) (hK : ∀ k ∈ Kset ε, ∀ x, inUJ ε x → F (k * x) = F k * F x)
    {a b : Fin n} (hab : ε a = ε b) (c d : Fin n) :
    EabV ε a b (EabV ε c d F) 1 = EabV ε a b F 1 * EabV ε c d F 1 := by
  obtain ⟨h1, h2⟩ := cpart_inK hab
  have h := fun g hg => eabV_left hs hK c d (g := g) hg
  show RdV _ _ 1 + Complex.I • RdV _ _ 1 = (RdV _ F 1 + Complex.I • RdV _ F 1) * _
  rw [rdV_one_of_eqK hs h h1, rdV_one_of_eqK hs h h2, add_mul, smul_mul_assoc]
end GlobalTheory.KTypeExists
