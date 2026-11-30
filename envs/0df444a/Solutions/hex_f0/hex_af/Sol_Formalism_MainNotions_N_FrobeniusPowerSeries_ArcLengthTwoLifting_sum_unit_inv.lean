-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwoLifting.sum_unit_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:48:08.515578+00:00
-- url     : https://prove2.me/submissions/3d5b8540-1abc-4949-a179-4fce963e1eea

import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_2e.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_e5.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AcoordSumVecMul
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_4f.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_PhiSqPi0PowEqPi0LambdaSq
import Theorems.hex_1a.hex_55.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwoLifting
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwoLifting
theorem _root_.solution {R : Type*} [CommRing R] {d₁ d : ℕ} (th : R) (hthu : IsUnit th) (G : Fin d₁ → R)
    (μ : Fin d₁ → Fin d → R) (k₀ : Fin d) (P : R)
    (hcr : ∀ j, ∑ m, G m * μ m j = if j = k₀ then P * th else 0) :
    ∀ j, ∑ m, (↑(hthu.unit⁻¹) * G m) * μ m j = if j = k₀ then P else 0 := by
  intro j
  have h1 : ∑ m, (↑(hthu.unit⁻¹) * G m) * μ m j = ↑(hthu.unit⁻¹) * ∑ m, G m * μ m j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [h1, hcr j]
  by_cases hj : j = k₀
  · rw [if_pos hj, if_pos hj]
    have := hthu.val_inv_mul
    linear_combination P * this
  · rw [if_neg hj, if_neg hj, mul_zero]
end Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwoLifting
