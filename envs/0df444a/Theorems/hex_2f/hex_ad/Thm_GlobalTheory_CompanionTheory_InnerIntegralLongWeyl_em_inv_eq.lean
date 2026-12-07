-- Prove2me | Theorems.hex_2f.hex_ad.Thm_GlobalTheory_CompanionTheory_InnerIntegralLongWeyl_em_inv_eq
-- name    : GlobalTheory.CompanionTheory.InnerIntegralLongWeyl.em_inv_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:05:09.806833+00:00
-- url     : https://prove2.me/theorems/2fada5ec-ba6a-5387-8324-8925372c9f98
-- title:
--   Inner Integral Long Weyl: em inv eq
-- statement:
--   The Inner Integral Long Weyl construction uses the em inv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InnerIntegralEqLeftPartialFourier.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InnerIntegralEqLeftPartialFourier.lean#L12-L30

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_b0.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralEqLeftPartialFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InnerIntegralLongWeyl
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.InnerIntegralLongWeyl.em_inv_eq (h : GL (Fin 2) F) : (em h)⁻¹ = em h⁻¹ := by sorry
