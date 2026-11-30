-- Prove2me | Theorems.hex_2a.hex_88.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_singleDecomp_isHomDecomp_0f5a17fdd176
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_singleDecomp_isHomDecomp_0f5a17fdd176
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:54:50.903518+00:00
-- url     : https://prove2.me/theorems/2a88230b-7e90-5fe3-bbce-9d1194c7da6f
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B single Decomp is Hom Decomp 0f5a17fdd176: P2 M Ground Theory Heights  Heights Theorem B single Decomp is Hom Decomp 0f5a17fdd176
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B single Decomp is Hom Decomp 0f5a17fdd176 construction uses the P2 M Ground Theory Heights  Heights Theorem B single Decomp is Hom Decomp 0f5a17fdd176 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SingleDecompIsHomDecomp.lean#L14-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SingleDecompIsHomDecomp.lean#L14-L35

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_24.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SingleDecompIsHomDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology

theorem P2M_GroundTheory_Heights__Heights_TheoremB_singleDecomp_isHomDecomp_0f5a17fdd176 (d : IndexData) (τ : Fin d.f) (Q : XPoly d)
    (hQ : Q.IsHomogeneous d.D) :
    IsHomDecomp d (RestTerms.blockPowerSum d.f d.N 1 τ * Q) (singleDecomp d τ Q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«singleDecomp_isHomDecomp» := P2M_GroundTheory_Heights__Heights_TheoremB_singleDecomp_isHomDecomp_0f5a17fdd176
