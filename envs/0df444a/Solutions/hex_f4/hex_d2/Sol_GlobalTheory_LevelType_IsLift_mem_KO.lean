-- Prove2me | solution 1 for GlobalTheory.LevelType.IsLift.mem_KO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:43:08.313682+00:00
-- url     : https://prove2.me/submissions/3a6954c4-e5c8-477d-bab3-72521ad9ef87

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
theorem _root_.solution (hp : resCard F = p) {g : GL n (ZMod p)} {h : GL n F} (H : IsLift g h) : h ∈ KO F n := by
  obtain ⟨κ, hκ, -⟩ := (isLift_iff hp g h).1 H
  exact ⟨κ, hκ⟩
end IsLift
end GlobalTheory.LevelType
