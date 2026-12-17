-- Prove2me | Theorems.hex_46.hex_19.Thm_GlobalTheory_RealPartDet_quad_eq_sum
-- name    : GlobalTheory.RealPartDet.quad_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:30:12.290571+00:00
-- url     : https://prove2.me/theorems/4619bbdd-9c61-54fb-ad1e-c4ad3ce60301
-- title:
--   Real Part Det: quad eq sum
-- statement:
--   The Real Part Det construction uses the quad eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealPartPosDefLogDetBoundOfConjugateComparable.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealPartPosDefLogDetBoundOfConjugateComparable.lean#L11-L14

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_df.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReLePowMulDetReStatement
import Definitions.hex_5c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPartPosDefLogDetBoundOfConjugateComparable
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

theorem GlobalTheory.RealPartDet.quad_eq_sum {ι : Type} [Fintype ι] (G : Matrix ι ι ℂ) (c : ι → ℂ) :
    star c ⬝ᵥ G *ᵥ c = ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j * G i j := by sorry
