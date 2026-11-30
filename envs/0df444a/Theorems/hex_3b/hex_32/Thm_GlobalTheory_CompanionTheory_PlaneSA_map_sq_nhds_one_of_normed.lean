-- Prove2me | Theorems.hex_3b.hex_32.Thm_GlobalTheory_CompanionTheory_PlaneSA_map_sq_nhds_one_of_normed
-- name    : GlobalTheory.CompanionTheory.PlaneSA.map_sq_nhds_one_of_normed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:08:13.945174+00:00
-- url     : https://prove2.me/theorems/3b32df01-36b1-55da-bbcd-7473918bca26
-- title:
--   Plane SA: map sq nhds one of normed
-- statement:
--   The Plane SA construction uses the map sq nhds one of normed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSquareRootsNearOne.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSquareRootsNearOne.lean#L10-L14

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_98.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSquareRootsNearOne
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA

theorem GlobalTheory.CompanionTheory.PlaneSA.map_sq_nhds_one_of_normed {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    (h2 : (2 : K) ≠ 0) : Filter.map (fun x : K => x ^ 2) (𝓝 1) = 𝓝 1 := by sorry
