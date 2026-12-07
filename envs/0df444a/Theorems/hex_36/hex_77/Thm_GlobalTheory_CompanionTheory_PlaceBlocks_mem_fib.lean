-- Prove2me | Theorems.hex_36.hex_77.Thm_GlobalTheory_CompanionTheory_PlaceBlocks_mem_fib
-- name    : GlobalTheory.CompanionTheory.PlaceBlocks.mem_fib
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:47.239483+00:00
-- url     : https://prove2.me/theorems/36770e0b-9f35-5a47-8da2-26ffcac1acad
-- title:
--   Place Blocks: mem fib
-- statement:
--   The Place Blocks construction uses the mem fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularGroup.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularGroup.lean#L37-L38

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_3a.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedSatake
import Definitions.hex_6b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaceBlocks
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.PlaceBlocks.mem_fib {v : Pl} {w : PlK K} : w ∈ fib K v ↔ vOf w = v := by sorry
