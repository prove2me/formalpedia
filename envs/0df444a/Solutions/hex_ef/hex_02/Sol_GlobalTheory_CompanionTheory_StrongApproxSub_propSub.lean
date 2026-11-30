-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StrongApproxSub.propSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:02:18.205133+00:00
-- url     : https://prove2.me/submissions/2c8d3ddd-09a3-4a3f-9ac4-f25c4ee82b8c

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Theorems.hex_b7.hex_9c.Thm_GlobalTheory_CompanionTheory_StrongApproxSub_topGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StrongApproxSub
namespace GlobalTheory.CompanionTheory.StrongApproxSub
theorem _root_.solution : Sa2.PropSub := by
  intro F E _ _ _ _ _ σ M J ε
  haveI := topGroup σ J
  exact ⟨(ratSupp σ J ε).topologicalClosure, rfl⟩
end GlobalTheory.CompanionTheory.StrongApproxSub
