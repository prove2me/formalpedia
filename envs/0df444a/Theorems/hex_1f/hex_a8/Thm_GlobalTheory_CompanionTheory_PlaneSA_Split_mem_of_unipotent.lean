-- Prove2me | Theorems.hex_1f.hex_a8.Thm_GlobalTheory_CompanionTheory_PlaneSA_Split_mem_of_unipotent
-- name    : GlobalTheory.CompanionTheory.PlaneSA.Split.mem_of_unipotent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:06:53.286407+00:00
-- url     : https://prove2.me/theorems/1fa85c79-2044-5310-bfcc-7ba8e2f7ed0a
-- title:
--   Split: mem of unipotent
-- statement:
--   The Split construction uses the mem of unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionIsotropicSplitAllPlaces.lean#L139-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionIsotropicSplitAllPlaces.lean#L139-L178

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
import Definitions.hex_09.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrongApproxClosureMul
import Definitions.hex_77.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhood
import Definitions.hex_e5.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIsotropicSplitAllPlaces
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Split
variable {K : Type*} [Field K]
variable {D A C B : K}

theorem GlobalTheory.CompanionTheory.PlaneSA.Split.mem_of_unipotent (hB : B = A ^ 2 - D * C ^ 2) (hD : D ≠ 0) (hB0 : B ≠ 0) (h2 : (2 : K) ≠ 0)
    (P : Set ℍ[K, D, 0, B]) (hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P)
    (hP : ∀ c : K, 1 + c • nP D A C B ∈ P) (hM : ∀ c : K, 1 + c • nM D A C B ∈ P)
    {g : ℍ[K, D, 0, B]} (hg : g.re ^ 2 - D * g.imI ^ 2 - B * g.imJ ^ 2 + D * B * g.imK ^ 2 = 1) :
    g ∈ P := by sorry
