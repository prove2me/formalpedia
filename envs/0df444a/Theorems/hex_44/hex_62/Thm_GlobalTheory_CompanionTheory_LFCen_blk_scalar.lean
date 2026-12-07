-- Prove2me | Theorems.hex_44.hex_62.Thm_GlobalTheory_CompanionTheory_LFCen_blk_scalar
-- name    : GlobalTheory.CompanionTheory.LFCen.blk_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:45.028876+00:00
-- url     : https://prove2.me/theorems/4462e3a4-468e-5eee-b139-24fe19bc2429
-- title:
--   LFCen: blk scalar
-- statement:
--   The LFCen construction uses the blk scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCentral.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCentral.lean#L49-L54

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_7c.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalWhittakerCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFCen
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LFCen.blk_scalar (a : Fˣ) (x : Fin 2 → F) :
    blk x * ((dg a a a : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
      ((dg2 a a : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * blk x := by sorry
