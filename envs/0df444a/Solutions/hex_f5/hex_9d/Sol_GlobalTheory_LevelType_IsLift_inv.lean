-- Prove2me | solution 1 for GlobalTheory.LevelType.IsLift.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:47:18.74769+00:00
-- url     : https://prove2.me/submissions/d4132761-1a3b-4487-985d-e84e7c9d0d7a

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContractNeZero
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelType
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.SmGL.DepthZero ValuativeRel Matrix
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {p : ℕ}
  {n : Type} [Fintype n] [DecidableEq n]
variable [Fact p.Prime]
namespace GlobalTheory.LevelType
namespace IsLift
theorem _root_.solution (hp : resCard F = p) {g : GL n (ZMod p)} {h : GL n F} (H : IsLift g h) : IsLift g⁻¹ h⁻¹ := by
  obtain ⟨κ, hκ, hr⟩ := (isLift_iff hp g h).1 H
  exact (isLift_iff hp _ _).2 ⟨κ⁻¹, by rw [map_inv, hκ], by rw [map_inv, hr]⟩
end IsLift
end GlobalTheory.LevelType
