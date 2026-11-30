-- Prove2me | Theorems.hex_2d.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_SliceFormLelong_ne_zero_of_mem_bf6342e133f2
-- name    : P2M_GroundTheory_Heights__Heights_SliceFormLelong_ne_zero_of_mem_bf6342e133f2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:19:30.686734+00:00
-- url     : https://prove2.me/theorems/2db818e9-92cf-554a-80a8-96dc247ebc71
-- title:
--   P2 M Ground Theory Heights  Heights Slice Form Lelong ne zero of mem bf6342e133f2: P2 M Ground Theory Heights  Heights Slice Form Lelong ne zero of mem bf6342e133f2
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Form Lelong ne zero of mem bf6342e133f2 construction uses the P2 M Ground Theory Heights  Heights Slice Form Lelong ne zero of mem bf6342e133f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceFormLelong.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceFormLelong.lean#L18-L22

import Mathlib
import Definitions.hex_e8.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormLelong
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_7b.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceComponents
import Definitions.hex_86.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormLelongCompact
import Definitions.hex_01.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegTail
import Definitions.hex_ba.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceWeightMassFinite
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_30.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceImmersiveGeneral
import Definitions.hex_c5.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_SliceCut
import Definitions.hex_a9.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceFormLelong
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Filter Topology Matrix ComplexSets
open scoped ContDiff

theorem P2M_GroundTheory_Heights__Heights_SliceFormLelong_ne_zero_of_mem_bf6342e133f2 {n : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} {ℓ : Fin n → ℂ}
    (hℓ : linForm ℓ - 1 ∈ I) {x : Fin n → ℂ} (hx : x ∈ zeroSet I) : x ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceFormLelong».«ne_zero_of_mem» := P2M_GroundTheory_Heights__Heights_SliceFormLelong_ne_zero_of_mem_bf6342e133f2
