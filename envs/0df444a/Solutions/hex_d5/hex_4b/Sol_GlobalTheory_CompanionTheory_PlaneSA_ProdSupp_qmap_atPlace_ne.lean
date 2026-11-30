-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.ProdSupp.qmap_atPlace_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:02:09.44425+00:00
-- url     : https://prove2.me/submissions/e1cbca75-45fa-47ca-b2f5-827cc96b9a34

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_77.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
import Theorems.hex_ed.hex_6c.Thm_GlobalTheory_CompanionTheory_PlaneSA_ProdSupp_qmap_place_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.ProdSupp
variable {F : Type} [Field F] [NumberField F] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.ProdSupp
theorem _root_.solution {u u' : Pl F} (h : u' ≠ u) (y : Q d β (Kp u)) :
    qmap (proj u') (atPlace u y) = 1 := by
  rw [atPlace, map_add, map_one, qmap_place_ne h, add_zero]
end GlobalTheory.CompanionTheory.PlaneSA.ProdSupp
