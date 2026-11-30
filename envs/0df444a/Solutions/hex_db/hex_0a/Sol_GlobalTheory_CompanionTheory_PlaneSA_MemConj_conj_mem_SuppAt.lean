-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.MemConj.conj_mem_SuppAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:31:06.562816+00:00
-- url     : https://prove2.me/submissions/fa977bc1-22d2-419a-9ed3-9bb2a833d9e8

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_6f.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureConjugationInvariant
import Theorems.hex_b1.hex_be.Thm_GlobalTheory_CompanionTheory_PlaneSA_qn_mul
import Theorems.hex_2a.hex_00.Thm_GlobalTheory_CompanionTheory_PlaneSA_qn_one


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.MemConj
variable {F : Type} [Field F] [NumberField F] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.MemConj
theorem _root_.solution {T : Set (Pl F)} {p q h : Q d β (AF F)} (hpq : p * q = 1)
    (hh : h ∈ SuppAt d β T) : p * h * q ∈ SuppAt d β T := by
  refine ⟨?_, fun u hu => ?_⟩
  · rw [qn_mul, qn_mul, hh.1, mul_one, ← qn_mul, hpq, qn_one]
  · rw [map_mul, map_mul, hh.2 u hu, mul_one, ← map_mul, hpq, map_one]
end GlobalTheory.CompanionTheory.PlaneSA.MemConj
