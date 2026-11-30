-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.RefLow.lamDeg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:10:24.186137+00:00
-- url     : https://prove2.me/submissions/368f4f6d-bf65-43c9-a09c-677c28274f44

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_1a.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightBoundedUnitStatement
import Definitions.hex_c4.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AmpleHeightBoundsStatement
import Definitions.hex_79.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightedFlagDegreeLowerBoundStatement
import Definitions.hex_f6.hex_40.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OrthogonalFlagDegreeComparisonStatement
import Definitions.hex_3b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalNormOutsideFiniteSet
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_f0.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RefLowerOfFibreInput
import Theorems.hex_31.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefLow_abs_sum_fin_le
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.RefLow
variable {K : Type} [Field K] [NumberField K] {E : HermitianBundle.{0} K} {Ψ : Type} [Fintype Ψ] {a b : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Ht.RefLow
theorem _root_.solution (A : FlagPair E Ψ a b) (h : Ψ × Fin (a + b) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hW : ∀ τ (i : Fin a), |h (τ, Fin.castAdd b i) - (A.W τ).grDeg i| ≤ C)
    (hS : ∀ τ (i : Fin b), |h (τ, Fin.natAdd a i) + (A.S τ).grDeg i.rev| ≤ C)
    (mu : Ψ → Fin (a + b) → ℝ) (hmu : ∀ τ i, |mu τ i| ≤ 2) :
    A.lamDeg mu ≤ -(∑ τ, ∑ l, mu τ l * h (τ, l)) + Fintype.card Ψ * (((a : ℝ) + b) * (2 * C)) := by
  have key : ∀ τ, -(∑ i : Fin a, mu τ (Fin.castAdd b i) * (A.W τ).grDeg i) +
      ∑ i : Fin b, mu τ (Fin.natAdd a i) * (A.S τ).grDeg i.rev ≤
      -(∑ l, mu τ l * h (τ, l)) + ((a : ℝ) + b) * (2 * C) := by
    intro τ
    have e : -(∑ i : Fin a, mu τ (Fin.castAdd b i) * (A.W τ).grDeg i) +
        ∑ i : Fin b, mu τ (Fin.natAdd a i) * (A.S τ).grDeg i.rev + ∑ l, mu τ l * h (τ, l) =
        ∑ i : Fin a, mu τ (Fin.castAdd b i) * (h (τ, Fin.castAdd b i) - (A.W τ).grDeg i) +
        ∑ i : Fin b, mu τ (Fin.natAdd a i) * (h (τ, Fin.natAdd a i) + (A.S τ).grDeg i.rev) := by
      rw [Fin.sum_univ_add]
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    have h1 := abs_sum_fin_le (fun i : Fin a =>
      mu τ (Fin.castAdd b i) * (h (τ, Fin.castAdd b i) - (A.W τ).grDeg i)) (2 * C) fun i => by
        rw [abs_mul]
        exact mul_le_mul (hmu _ _) (hW τ i) (abs_nonneg _) (by norm_num)
    have h2 := abs_sum_fin_le (fun i : Fin b =>
      mu τ (Fin.natAdd a i) * (h (τ, Fin.natAdd a i) + (A.S τ).grDeg i.rev)) (2 * C) fun i => by
        rw [abs_mul]
        exact mul_le_mul (hmu _ _) (hS τ i) (abs_nonneg _) (by norm_num)
    have h1' := (abs_le.1 h1).2
    have h2' := (abs_le.1 h2).2
    nlinarith
  unfold FlagPair.lamDeg
  refine (Finset.sum_le_sum fun τ _ => key τ).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  simp
end GlobalTheory.CompanionTheory.Ar.Ht.RefLow
