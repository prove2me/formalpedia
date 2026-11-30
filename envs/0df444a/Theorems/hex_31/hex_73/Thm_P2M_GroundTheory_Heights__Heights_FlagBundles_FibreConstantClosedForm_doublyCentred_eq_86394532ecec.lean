-- Prove2me | Theorems.hex_31.hex_73.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_doublyCentred_eq_86394532ecec
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_doublyCentred_eq_86394532ecec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:15:52.156527+00:00
-- url     : https://prove2.me/theorems/31734263-402f-5bf1-9499-d5ccf2c49775
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form doubly Centred eq 86394532ecec: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form doubly Centred e
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form doubly Centred eq 86394532ecec construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form doubly Centred eq 86394532ecec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L126-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L126-L156

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_doublyCentred_eq_86394532ecec (g : MvPolynomial (Fin 2) ℝ) (c : ℝ) :
    doublyCentred g c = ∑ d ∈ g.support, g.coeff d *
      (centredPrimitive (Polynomial.X ^ d 0) c * centredPrimitive (Polynomial.X ^ d 1) c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«doublyCentred_eq» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_doublyCentred_eq_86394532ecec
