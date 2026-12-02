-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.ConjStep.star_mem_suppAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:26:11.811521+00:00
-- url     : https://prove2.me/submissions/64c27f4e-b2e2-47e9-a973-a50d35570f28

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_0d.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionConjugateApproximationStatement
import Definitions.hex_80.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionClassNumberFiniteStatement
import Definitions.hex_be.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjClosure
import Theorems.hex_e9.hex_3b.Thm_GlobalTheory_CompanionTheory_PlaneSA_qn_star
import Theorems.hex_a2.hex_8a.Thm_GlobalTheory_CompanionTheory_PlaneSA_star_mul_eq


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.ConjStep
variable {F : Type} [Field F] [NumberField F] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.ConjStep
theorem _root_.solution {T : Set (Pl F)} {g : Q d β (AF F)} (hg : g ∈ SuppAt d β T) :
    star g ∈ SuppAt d β T := by
  have h1 : star g * g = 1 := by rw [star_mul_eq, hg.1, map_one]
  refine ⟨by rw [qn_star, hg.1], fun u hu => ?_⟩
  have h2 := congrArg (qmap (proj u)) h1
  rwa [map_mul, hg.2 u hu, mul_one, map_one] at h2
end GlobalTheory.CompanionTheory.PlaneSA.ConjStep
