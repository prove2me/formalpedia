-- Prove2me | Theorems.hex_09.hex_af.Thm_GlobalTheory_CompanionTheory_SatakeBessel_coe_dg
-- name    : GlobalTheory.CompanionTheory.SatakeBessel.coe_dg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:52:00.294096+00:00
-- url     : https://prove2.me/theorems/09af0b69-808a-581d-a8d0-bd521b7fff31
-- title:
--   Satake Bessel: coe dg
-- statement:
--   The Satake Bessel construction uses the coe dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitOfOneAdd.lean#L44-L45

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
variable {F : Type} [Field F] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SatakeBessel.coe_dg (i₀ : Fin n) (s : Fˣ) : ((dg i₀ s : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
    diagonal fun i => ((Pi.mulSingle i₀ s : Fin n → Fˣ) i : F) := by sorry
