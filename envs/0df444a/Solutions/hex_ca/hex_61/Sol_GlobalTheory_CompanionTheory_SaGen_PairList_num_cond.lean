-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.PairList.num_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:00:38.55476+00:00
-- url     : https://prove2.me/submissions/525cccfc-a8c8-4f8c-a0bf-4b11a7972194

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_ce.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionsGenerateSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.PairList
open Matrix
variable {R : Type} [CommRing R] {M : ℕ}
namespace GlobalTheory.CompanionTheory.SaGen.PairList
theorem _root_.solution (c : R →+* R) {n k l : R} (hn : IsUnit n) (hcn : c n = n) (hl : l * c l = 1)
    (hk : k * n = l - 1) : k + c k + c k * k * n = 0 := by
  have h1 : c k * n = c l - 1 := by
    have := congrArg c hk
    rwa [map_mul, hcn, map_sub, map_one] at this
  apply hn.mul_right_cancel
  calc (k + c k + c k * k * n) * n = k * n + c k * n + (c k * n) * (k * n) := by ring
    _ = l * c l - 1 := by rw [hk, h1]; ring
    _ = 0 * n := by rw [hl]; ring
end GlobalTheory.CompanionTheory.SaGen.PairList
