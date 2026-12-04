-- Prove2me | solution 1 for GlobalTheory.T.plane_strong_approx_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:29:18.38565+00:00
-- url     : https://prove2.me/submissions/1a8e192d-49e8-45b0-bcf7-52b5b7671acc

import Mathlib
import Definitions.hex_2b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxHolds
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_10.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxHoldsStatement
import Theorems.hex_ca.hex_0c.Thm_GlobalTheory_CompanionTheory_PlaneSA_plane


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Sa2.PropPlane := by
  first | exact @GlobalTheory.CompanionTheory.PlaneSA.plane | exact GlobalTheory.CompanionTheory.PlaneSA.plane | (intros; apply GlobalTheory.CompanionTheory.PlaneSA.plane <;> assumption)
end _root_.GlobalTheory.T
