-- Prove2me | solution 1 for GlobalTheory.T.adelic_quaternion_local_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:19:34.41765+00:00
-- url     : https://prove2.me/submissions/c1c8b6b3-5174-4877-992a-d70537d23261

import Mathlib
import Definitions.hex_5d.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionLocalUnits
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_83.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionLocalUnitsStatement
import Theorems.hex_41.hex_e5.Thm_GlobalTheory_CompanionTheory_PlaneSA_LocalUnit_exists_adelic_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (d β : F) (T : Finset (Pl F)) (y : (u : Pl F) → (Q d β (Kp u))ˣ),
  ∃ Y : (Q d β (AF F))ˣ, (∀ u ∈ T, qmap (proj u) (Y : Q d β (AF F)) = y u) ∧
    ∀ u, u ∉ T → qmap (proj u) (Y : Q d β (AF F)) = 1 := by
  first | exact @GlobalTheory.CompanionTheory.PlaneSA.LocalUnit.exists_adelic_unit | exact GlobalTheory.CompanionTheory.PlaneSA.LocalUnit.exists_adelic_unit | (intros; apply GlobalTheory.CompanionTheory.PlaneSA.LocalUnit.exists_adelic_unit <;> assumption)
end _root_.GlobalTheory.T
