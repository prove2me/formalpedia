-- Prove2me | Theorems.hex_06.hex_60.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_one_apply_mem
-- name    : GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.one_apply_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:51:59.29508+00:00
-- url     : https://prove2.me/theorems/0660ca1c-9b76-52fe-a4f9-c38cd739ab25
-- title:
--   Large Lattice: one apply mem
-- statement:
--   The Large Lattice construction uses the one apply mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean#L111-L116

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

theorem GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.one_apply_mem {ι : Type} [DecidableEq ι] (i j : ι) :
    (1 : Matrix ι ι F) i j ∈ 𝒪[F] := by sorry
