-- Prove2me | Theorems.hex_2a.hex_45.Thm_GlobalTheory_CompanionTheory_GJHaar_ch_g
-- name    : GlobalTheory.CompanionTheory.GJHaar.ch_g
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:40.049565+00:00
-- url     : https://prove2.me/theorems/2a45fa10-5b13-5d50-8836-1d73ef9a2a78
-- title:
--   GJHaar: ch g
-- statement:
--   The GJHaar construction uses the ch g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusOne.lean#L130-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusOne.lean#L130-L135

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GJHaar.ch_g (x : F) (y : Fˣ) {r : Fin 2 → F} (h : r 1 ≠ 0) :
    ch (uni2 x * dg2 y 1 * hr r : GL (Fin 2) F) = ent r (x * r 1) ((y : F) / r 1 + x * r 0) := by sorry
