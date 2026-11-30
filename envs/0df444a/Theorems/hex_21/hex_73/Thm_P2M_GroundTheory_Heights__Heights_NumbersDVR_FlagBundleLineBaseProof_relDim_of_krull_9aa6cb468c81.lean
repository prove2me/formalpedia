-- Prove2me | Theorems.hex_21.hex_73.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBaseProof_relDim_of_krull_9aa6cb468c81
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBaseProof_relDim_of_krull_9aa6cb468c81
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:36:30.268126+00:00
-- url     : https://prove2.me/theorems/217375b8-fe2f-5fdd-ba10-9a9550f0a44f
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Flag Bundle Line Base Proof rel Dim of krull 9aa6cb468c81: P2 M Ground Theory Heights  Heights Numbers DVR Flag Bundle Line Base Proof rel Dim of krull
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Flag Bundle Line Base Proof rel Dim of krull 9aa6cb468c81 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Flag Bundle Line Base Proof rel Dim of krull 9aa6cb468c81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PFlagBundleLineBase.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PFlagBundleLineBase.lean#L37-L41

import Mathlib
import Definitions.hex_e4.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagBundle
import Definitions.hex_d8.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagLineSection
import Definitions.hex_dc.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagLineDegree
import Definitions.hex_82.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PNumericalSegre
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_fe.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagBundleLineBase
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.FlagBundleLineBaseProof

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBaseProof_relDim_of_krull_9aa6cb468c81 {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} (F : Type)
    [Field F] (I : Ideal (MRing ι F)) (e : ℕ)
    (h : ringKrullDim (MRing ι F ⧸ I) = ((e + Fintype.card K : ℕ) : WithBot ℕ∞)) :
    FieldNumbers.relDim I = ((e : ℕ) : WithBot (WithTop ℤ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«FlagBundleLineBaseProof».«relDim_of_krull» := P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBaseProof_relDim_of_krull_9aa6cb468c81
