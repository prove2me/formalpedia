-- Prove2me | solution 1 for GlobalTheory.MemLoc.ThetaD.toC_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:46:16.249243+00:00
-- url     : https://prove2.me/submissions/d0dde95f-ba9d-4435-9dc9-1d8afc3573d2

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Theorems.hex_e8.hex_e0.Thm_GlobalTheory_MemLoc_ThetaD_toC_alg
import Theorems.hex_4b.hex_36.Thm_CrisToComplexAlgebra_Bridge_toC_alg
import Theorems.hex_01.hex_e4.Thm_GlobalTheory_RingIface_toC_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ThetaD
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.MemLoc.ThetaD
theorem _root_.solution : Function.Injective (Per.toC l) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj ((l : ℕ) : Per.OC l) x
  have h := congrArg (Per.toC l) ha
  rw [map_mul, hx, zero_mul, toC_alg] at h
  have h0 : a = 0 := Subtype.ext h.symm
  rw [h0, map_zero] at ha
  exact ((IsLocalization.Away.algebraMap_isUnit ((l : ℕ) : Per.OC l)).pow n).mul_left_eq_zero.1 ha
end GlobalTheory.MemLoc.ThetaD
