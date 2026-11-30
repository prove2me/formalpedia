-- Prove2me | solution 1 for GlobalTheory.FGDepth.CharBound.coeff_mvExp_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:03:43.226921+00:00
-- url     : https://prove2.me/submissions/6a3ffa67-28f4-4eb0-b5c2-1eb4bd7662db

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntProdRename
import Theorems.hex_d6.hex_dc.Thm_Formalism_L2_Th1_C_constantCoeff_mvExp
import Theorems.hex_bf.hex_07.Thm_Formalism_L2_Th1_C_mvExp_neg
import Theorems.hex_eb.hex_1f.Thm_Formalism_L2_Th1_C_pderiv_mvExp
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply



set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.CharBound
noncomputable section
variable {C : Type} [Field C]
variable [CharZero C]
namespace GlobalTheory.FGDepth.CharBound
theorem _root_.solution {σ : Type} [Fintype σ] (c : σ → C) (α : σ →₀ ℕ) :
    coeff α (Formalism.L2.Th1.C.mvExp (∑ s, c s • (X s : MvPowerSeries σ C))) =
      α.prod fun s n => c s ^ n / (n.factorial : C) := by
  classical
  set L : MvPowerSeries σ C := ∑ s, c s • (X s : MvPowerSeries σ C) with hLdef
  have hL : constantCoeff L = 0 := by simp [hLdef]
  have hnL : constantCoeff (-L) = 0 := by rw [map_neg, hL, neg_zero]
  let g : MvPowerSeries σ C := fun β => β.prod fun s n => c s ^ n / (n.factorial : C)
  have hg : ∀ β, coeff β g = ∏ s, c s ^ β s / ((β s).factorial : C) := fun β => by
    show (β.prod fun s n => c s ^ n / (n.factorial : C)) = _
    exact Finsupp.prod_fintype _ _ (fun s => by simp)
  have hpL : ∀ i, pderiv C i L = c i • (1 : MvPowerSeries σ C) := fun i => by
    simp [hLdef, pderiv_X, Pi.single_apply]
  have hpg : ∀ i, pderiv C i g = c i • g := fun i => by
    ext β
    rw [coeff_pderiv, hg, coeff_smul, hg, Fintype.prod_eq_mul_prod_compl i,
      Fintype.prod_eq_mul_prod_compl i (fun s => c s ^ β s / ((β s).factorial : C))]
    have hrest : ∏ s ∈ ({i}ᶜ : Finset σ), c s ^ (β + Finsupp.single i 1 : σ →₀ ℕ) s /
        (((β + Finsupp.single i 1 : σ →₀ ℕ) s).factorial : C) =
        ∏ s ∈ ({i}ᶜ : Finset σ), c s ^ β s / ((β s).factorial : C) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have hs' : s ≠ i := by simpa using hs
      simp [Finsupp.single_apply, Ne.symm hs']
    rw [hrest]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    rw [Nat.factorial_succ]
    have h0 : ((β i).factorial : C) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h1 : ((β i : C) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
    push_cast
    field_simp
    ring
  have hcg : constantCoeff g = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hg]
    simp
  have key : g * Formalism.L2.Th1.C.mvExp (-L) = 1 := by
    refine pderiv.ext (fun i => ?_) ?_
    · rw [Derivation.leibniz, Formalism.L2.Th1.C.pderiv_mvExp hnL, map_neg, hpL, hpg, pderiv_one]
      simp only [smul_eq_mul, Algebra.smul_def]
      ring
    · rw [map_mul, hcg, Formalism.L2.Th1.C.constantCoeff_mvExp hnL, map_one, mul_one]
  have hE : Formalism.L2.Th1.C.mvExp L = g := by
    calc Formalism.L2.Th1.C.mvExp L = (g * Formalism.L2.Th1.C.mvExp (-L)) * Formalism.L2.Th1.C.mvExp L := by
          rw [key, one_mul]
      _ = g := by rw [mul_assoc, Formalism.L2.Th1.C.mvExp_neg hL, mul_one]
  rw [hE]
  rfl
end GlobalTheory.FGDepth.CharBound
