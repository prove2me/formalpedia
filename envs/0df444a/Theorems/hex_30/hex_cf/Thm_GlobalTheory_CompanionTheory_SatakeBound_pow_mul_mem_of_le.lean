-- Prove2me | Theorems.hex_30.hex_cf.Thm_GlobalTheory_CompanionTheory_SatakeBound_pow_mul_mem_of_le
-- name    : GlobalTheory.CompanionTheory.SatakeBound.pow_mul_mem_of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:52:17.129896+00:00
-- url     : https://prove2.me/theorems/30cf57e3-3d6f-5176-998e-495719f6d203
-- title:
--   Satake Bound: pow mul mem of le
-- statement:
--   The Satake Bound construction uses the pow mul mem of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPowMulMemInteger.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPowMulMemInteger.lean#L37-L41

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_77.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPowMulMemInteger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.JacquetShalikaLocal MeasureTheory
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
open GroundTheory.Automorphic.GLnLocal

theorem GlobalTheory.CompanionTheory.SatakeBound.pow_mul_mem_of_le {M M' : ℕ} (h : M ≤ M') {a : F}
    (ha : (uniformizer F : F) ^ M * a ∈ 𝒪[F]) : (uniformizer F : F) ^ M' * a ∈ 𝒪[F] := by sorry
