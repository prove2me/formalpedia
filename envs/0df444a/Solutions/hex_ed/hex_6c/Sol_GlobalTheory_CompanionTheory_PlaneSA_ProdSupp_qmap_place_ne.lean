-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.ProdSupp.qmap_place_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:49:44.348794+00:00
-- url     : https://prove2.me/submissions/be40d95b-3016-4f76-8b93-258a2d05120e

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_77.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
import Theorems.hex_cf.hex_69.Thm_GlobalTheory_CompanionTheory_PlaneSA_proj_inc_ne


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
theorem _root_.solution {u u' : Pl F} (h : u' ≠ u) (x : Q d β (Kp u)) :
    qmap (proj u') (place u x) = 0 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> exact proj_inc_ne h _
end GlobalTheory.CompanionTheory.PlaneSA.ProdSupp
