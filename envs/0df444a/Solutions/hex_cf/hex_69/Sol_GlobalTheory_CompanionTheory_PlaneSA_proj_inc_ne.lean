-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.proj_inc_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:59:11.873488+00:00
-- url     : https://prove2.me/submissions/3c620593-2674-464f-856d-62d3a8a65f34

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA
variable (F : Type) [Field F] [NumberField F]
variable {F}
namespace GlobalTheory.CompanionTheory.PlaneSA
theorem _root_.solution {u u' : Pl F} (h : u' ≠ u) (y : Kp u) : proj u' (inc u y) = 0 := by
  classical
  cases u with
  | inl w =>
    cases u' with
    | inl w' => exact Pi.single_eq_of_ne (fun h' => h (congrArg Sum.inl h')) y
    | inr v' => rfl
  | inr v =>
    cases u' with
    | inl w' => rfl
    | inr v' => exact Pi.single_eq_of_ne (fun h' => h (congrArg Sum.inr h')) y
end GlobalTheory.CompanionTheory.PlaneSA
