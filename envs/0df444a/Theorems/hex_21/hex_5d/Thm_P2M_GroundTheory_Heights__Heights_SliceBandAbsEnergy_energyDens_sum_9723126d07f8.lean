-- Prove2me | Theorems.hex_21.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_energyDens_sum_9723126d07f8
-- name    : P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_energyDens_sum_9723126d07f8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:35:54.39919+00:00
-- url     : https://prove2.me/theorems/215d2b26-0270-565e-b2d0-95163ecec460
-- title:
--   P2 M Ground Theory Heights  Heights Slice Band Abs Energy energy Dens sum 9723126d07f8: P2 M Ground Theory Heights  Heights Slice Band Abs Energy energy Dens sum 9723126d07f8
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Band Abs Energy energy Dens sum 9723126d07f8 construction uses the P2 M Ground Theory Heights  Heights Slice Band Abs Energy energy Dens sum 9723126d07f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBandAbsEnergy.lean#L50-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBandAbsEnergy.lean#L50-L67

import Mathlib
import Definitions.hex_c8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceTubeBandAbsEnergy
import Definitions.hex_e4.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandEnergy
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_8f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandAbsEnergy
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceBandAbsEnergy
variable {n e : ℕ}
open Classical

theorem P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_energyDens_sum_9723126d07f8 (h : HermNorm n) {J : Ideal (MvPolynomial (Fin n) ℂ)} {ℓ : Fin n → ℂ}
    {A : Matrix (Fin (e + 1)) (Fin n) ℂ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℂ) → ℝ)
    {y : Fin (e + 1) → ℂ} (hfin : (fibre (J ⊔ Ideal.span {linForm ℓ - 1}) A y).Finite) :
    chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => ∑ k ∈ s, f k x)
        (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
      chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => (∑ k ∈ s, f k x) * Real.log (h.dualNorm x))
        (fun _ x => Real.log (h.dualNorm x)) y =
    ∑ k ∈ s, (chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A (f k)
        (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
      chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => f k x * Real.log (h.dualNorm x))
        (fun _ x => Real.log (h.dualNorm x)) y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceBandAbsEnergy».«energyDens_sum» := P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_energyDens_sum_9723126d07f8
