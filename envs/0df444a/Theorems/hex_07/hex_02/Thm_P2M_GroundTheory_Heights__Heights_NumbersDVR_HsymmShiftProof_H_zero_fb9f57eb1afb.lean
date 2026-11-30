-- Prove2me | Theorems.hex_07.hex_02.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_H_zero_fb9f57eb1afb
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_H_zero_fb9f57eb1afb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:41:26.55879+00:00
-- url     : https://prove2.me/theorems/070284aa-f2b1-5a50-a0c1-2949f6a5d2d8
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof H zero fb9f57eb1afb: P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof H zero fb9f57eb1afb
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof H zero fb9f57eb1afb construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof H zero fb9f57eb1afb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PHsymmShift.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PHsymmShift.lean#L79-L81

import Mathlib
import Definitions.hex_fd.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsHsymmShift
import Definitions.hex_82.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PNumericalSegre
import Definitions.hex_4c.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_RingKrullDimQuotComapRename
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_b0.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHsymmShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.HsymmShiftProof
open NumericalSegreProof
variable {F : Type u} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_H_zero_fb9f57eb1afb (W : Ideal (MRing ι F)) {n : ℕ} (x : Fin n → K → ℤ) (L : List (K → ℤ)) :
    H W x 0 L = intNumL F W L := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«HsymmShiftProof».«H_zero» := P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_H_zero_fb9f57eb1afb
