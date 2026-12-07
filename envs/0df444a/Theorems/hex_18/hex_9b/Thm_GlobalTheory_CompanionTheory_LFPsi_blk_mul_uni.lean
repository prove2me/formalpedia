-- Prove2me | Theorems.hex_18.hex_9b.Thm_GlobalTheory_CompanionTheory_LFPsi_blk_mul_uni
-- name    : GlobalTheory.CompanionTheory.LFPsi.blk_mul_uni
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:40.677907+00:00
-- url     : https://prove2.me/theorems/189b70d6-3cd8-5ed4-824d-aca3c780ee47
-- title:
--   LFPsi: blk mul uni
-- statement:
--   The LFPsi construction uses the blk mul uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCharacter.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCharacter.lean#L18-L23

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_dc.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalWhittakerCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFPsi
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LFPsi.blk_mul_uni (a y z : F) (x : Fin 2 → F) :
    blk x * ((uni a y z : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
      ((uni2 a : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * blk (tv a y z x) := by sorry
