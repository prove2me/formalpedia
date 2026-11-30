-- Prove2me | Theorems.hex_08.hex_dd.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_exists_pow_mul_mem
-- name    : GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.exists_pow_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:52:02.153322+00:00
-- url     : https://prove2.me/theorems/08dd534d-c7f3-50b9-baf0-7bc5b51a9a20
-- title:
--   Large Lattice: exists pow mul mem
-- statement:
--   The Large Lattice construction uses the exists pow mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean#L17-L27

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_1a.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.exists_pow_mul_mem (a : F) : ∃ M : ℕ, (uniformizer F : F) ^ M * a ∈ 𝒪[F] := by sorry
