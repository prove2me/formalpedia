-- Prove2me | Theorems.hex_28.hex_84.Thm_GlobalTheory_CompanionTheory_SatakeBessel_sc_mulVec
-- name    : GlobalTheory.CompanionTheory.SatakeBessel.sc_mulVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:00.23355+00:00
-- url     : https://prove2.me/theorems/2884b572-3b9b-5c3b-be7f-24c30cf975fb
-- title:
--   Satake Bessel: sc mul Vec
-- statement:
--   The Satake Bessel construction uses the sc mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L114-L117

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_d9.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitOfOneAdd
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBessel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GlobalTheory.CompanionTheory.SatakeBessel.sc_mulVec (s : Fˣ) (x : Fin (0 + 1) → F) :
    ((sc s : GL (Fin (0 + 1)) F) : Matrix (Fin (0 + 1)) (Fin (0 + 1)) F) *ᵥ x = fun i => (s : F) * x i := by sorry
