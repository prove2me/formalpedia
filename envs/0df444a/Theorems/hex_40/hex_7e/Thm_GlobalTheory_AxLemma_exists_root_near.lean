-- Prove2me | Theorems.hex_40.hex_7e.Thm_GlobalTheory_AxLemma_exists_root_near
-- name    : GlobalTheory.AxLemma.exists_root_near
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T06:33:49.932337+00:00
-- url     : https://prove2.me/theorems/407eafea-1fd8-594c-ac21-de3929292d56
-- title:
--   Ax Lemma: exists root near
-- statement:
--   The Ax Lemma construction uses the exists root near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundedOrbitHasNearbyFixedPoint.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundedOrbitHasNearbyFixedPoint.lean#L33-L41

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_5f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRootNormSubPowLe
import Definitions.hex_a9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedOrbitHasNearbyFixedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open Polynomial
open GlobalTheory GlobalTheory.AxLemma
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]

theorem GlobalTheory.AxLemma.exists_root_near [IsAlgClosed K] (p : K[X]) (hp : 0 < p.natDegree) (x : K) :
    ∃ b ∈ p.roots, ‖p.leadingCoeff‖ * ‖b - x‖ ^ p.natDegree ≤ ‖p.eval x‖ := by sorry
