-- Prove2me | Theorems.hex_1e.hex_f2.Thm_GlobalTheory_RealPartDet_quad_half_re
-- name    : GlobalTheory.RealPartDet.quad_half_re
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:33:12.883211+00:00
-- url     : https://prove2.me/theorems/1ef2ec66-fb7a-50d2-a3ba-b0cbe1a64a36
-- title:
--   Real Part Det: quad half re
-- statement:
--   The Real Part Det construction uses the quad half re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealPartPosDefLogDetBoundOfConjugateComparable.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealPartPosDefLogDetBoundOfConjugateComparable.lean#L30-L35

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_df.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReLePowMulDetReStatement
import Definitions.hex_5c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPartPosDefLogDetBoundOfConjugateComparable
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.RealPartDet
open Matrix

theorem GlobalTheory.RealPartDet.quad_half_re {ι : Type} [Fintype ι] (G : Matrix ι ι ℂ) (c : ι → ℂ) :
    (star c ⬝ᵥ ((2 : ℂ)⁻¹ • (G + Gᵀ)) *ᵥ c).re
      = ((star c ⬝ᵥ G *ᵥ c).re + (star c ⬝ᵥ Gᵀ *ᵥ c).re) / 2 := by sorry
