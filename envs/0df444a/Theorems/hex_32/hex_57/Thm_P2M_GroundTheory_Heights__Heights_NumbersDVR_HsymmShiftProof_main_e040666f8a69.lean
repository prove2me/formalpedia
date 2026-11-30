-- Prove2me | Theorems.hex_32.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_main_e040666f8a69
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_main_e040666f8a69
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:41:05.919479+00:00
-- url     : https://prove2.me/theorems/3257b8be-44ff-5689-a0ec-da1d4d28d3d7
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof main e040666f8a69: P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof main e040666f8a69
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof main e040666f8a69 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof main e040666f8a69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PHsymmShift.lean#L133-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PHsymmShift.lean#L133-L180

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_main_e040666f8a69 (W : Ideal (MRing ι F)) (hW : IsMultiProjPrime W) (s : K → ℤ) :
    ∀ (N : ℕ) (x : Fin (N + 1) → K → ℤ) (r : ℕ) (Y : List (K → ℤ)),
    FieldNumbers.relDim W = ((r + Y.length : ℕ) : WithBot (WithTop ℤ)) →
    H W (fun i => x i + s) r Y =
      ∑ k ∈ Finset.range (r + 1), ((N + r).choose k : ℤ) * H W x (r - k) (List.replicate k s ++ Y)
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«HsymmShiftProof».«main» := P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_main_e040666f8a69
