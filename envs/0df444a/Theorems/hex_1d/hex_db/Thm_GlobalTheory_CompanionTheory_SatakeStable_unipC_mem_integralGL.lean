-- Prove2me | Theorems.hex_1d.hex_db.Thm_GlobalTheory_CompanionTheory_SatakeStable_unipC_mem_integralGL
-- name    : GlobalTheory.CompanionTheory.SatakeStable.unipC_mem_integralGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:52:01.287448+00:00
-- url     : https://prove2.me/theorems/1ddbfa89-53fd-56c5-8564-f915356af061
-- title:
--   Satake Stable: unip C mem integral GL
-- statement:
--   The Satake Stable construction uses the unip C mem integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipCMemIntegralGL.lean#L74-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipCMemIntegralGL.lean#L74-L96

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fb.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipCMemIntegralGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeStable
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.SatakeStable.fintypeResidueStable

theorem GlobalTheory.CompanionTheory.SatakeStable.unipC_mem_integralGL (S : Finset (Fin n)) (c : Pairs S → 𝓀[F]) :
    unipC S c ∈ integralGL F n := by sorry
