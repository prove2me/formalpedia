-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.jUnit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:23:36.317127+00:00
-- url     : https://prove2.me/submissions/5043cf0d-46db-49e6-80e3-63169b310c63

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_2d.hex_12.Thm_GlobalTheory_ThLoc_GoodTwo_norm_jInv_le_one
import Theorems.hex_3b.hex_0a.Thm_GlobalTheory_ThLoc_GoodTwo_disc_ne_zero
import Theorems.hex_59.hex_55.Thm_GlobalTheory_ThLoc_GoodTwo_disc_of_mul
import Theorems.hex_c7.hex_ba.Thm_Formalism_L2_Th1_F_PeriodAreaSignLemmas_disc_ne_zero
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO



set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
open Formalism.L2.Th1.CM (HasCMBy omegaK jInv)
open Formalism.L2.Th1.F (scalePair)
namespace GlobalTheory.ThLoc.GoodTwo
theorem _root_.solution (hW : TwoIsog) (hN : NormPow) (hC : Chain) (hR : RootCubic) (hU : UnitOfRoot)
    (hP : UnitChoice) : JUnit := by
  intro d L hsf hd hL ι
  obtain ⟨h, x, y, hh, hy, hxy⟩ := hN d hsf hd
  obtain ⟨π, hπ, hπ1⟩ := hP d hd h x y hh hy hxy ι
  obtain ⟨M, hM0, hMcm, hMidx, hMh⟩ := hC d L hd hL h x y hy hxy π hπ
  have hd4 : d % 4 = 3 := by omega
  have hπ0 : π ≠ 0 := by
    rintro rfl
    simp at hπ1
  set r : ℕ → ℂ := fun i => disc (M (i + 1)) / disc (M i) with hr_def

  have hcub : ∀ i, i < h → (r i + 16) ^ 3 = jInv (M i) * r i := by
    intro i hi
    have e := hW (M i) (M (i + 1)) (hMidx i hi)
    have h0 := disc_ne_zero (M i)
    simp only [hr_def]
    field_simp
    linear_combination e
  have hcubι : ∀ i, i < h → (ι (r i) + 16) ^ 3 = ι (jInv (M i)) * ι (r i) := by
    intro i hi
    have := congrArg ι (hcub i hi)
    simpa [map_add, map_pow, map_mul, map_ofNat] using this
  have hle : ∀ i, i < h → ‖ι (r i)‖ ≤ 1 := fun i hi =>
    hR _ _ (norm_jInv_le_one d (M i) hsf hd4 (hMcm i) 2 ι) (hcubι i hi)

  have htel : ∀ n, ∏ i ∈ Finset.range n, r i = disc (M n) / disc (M 0) := by
    intro n
    induction n with
    | zero => simp [div_self (disc_ne_zero (M 0))]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      simp only [hr_def]
      have := disc_ne_zero (M n)
      have := disc_ne_zero (M 0)
      field_simp
  have hprod : ∏ i ∈ Finset.range h, r i = π ^ 12 := by
    rw [htel, disc_of_mul L (M h) π hπ0 hMh, hM0]
    field_simp [disc_ne_zero L]
  have hnorm : ∏ i ∈ Finset.range h, ‖ι (r i)‖ = 1 := by
    rw [← norm_prod, ← map_prod, hprod, map_pow, norm_pow, hπ1, one_pow]
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  rw [Finset.prod_range_succ'] at hnorm
  have hrest : ∏ i ∈ Finset.range k, ‖ι (r (i + 1))‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i hi => hle (i + 1) (by simp at hi; omega))
  have h0le := hle 0 (by omega)
  have hr0 : ‖ι (r 0)‖ = 1 := by
    have := mul_le_of_le_one_left (norm_nonneg (ι (r 0))) hrest
    linarith
  have := hU _ _ hr0 (hcubι 0 (by omega))
  rwa [hM0] at this
end GlobalTheory.ThLoc.GoodTwo
