-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.geoFun_linA_pow_of_realTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:17:36.540153+00:00
-- url     : https://prove2.me/submissions/1c744e3e-3215-42f4-8ead-92e38280957e

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_ea.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsC2AtOfIsPotential
import Definitions.hex_c0.hex_68.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerGeometricAgreement
import Theorems.hex_45.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealGeo_line_smooth
import Theorems.hex_03.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealGeo_geoMono_word
import Theorems.hex_47.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealGeo_geoFun_pow
import Theorems.hex_b3.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealGeo_linA_eq
import Theorems.hex_05.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealGeo_line_deg
import Theorems.hex_23.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealGeo_prod_coef
import Theorems.hex_b3.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_Top_RealGeo_sum_coef_lineCoef
import Theorems.hex_3c.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_geoMono_word
import Theorems.hex_68.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_isSmoothHerm_combLine
import Theorems.hex_fc.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_mInt_combLine_eq
import Theorems.hex_36.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_mInt_potOf_eq_of_deg
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
noncomputable section
open MvPolynomial ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem _root_.solution : PB.Inputs → ∀ II : IntersectionSystem, IsFullIntersectionSystem II →
    ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (M : RootModel Ψ N)
    (S : PB.AnSys (dimFl Ψ N) (Option (Ψ × Fin N))) (n : ℕ) (R : RealTie M S n) (lam : Wt Ψ N) (s : ℝ),
    (n : ℝ) * M.geoFun (linA lam s ^ dimFl Ψ N) =
      eval (PB.gapS (fun x => lam x.1 x.2) (s / M.kA)) S.degPoly := by
  intro hI _ _ Ψ _ _ N M S n R lam s
  classical
  have hδ : (M.δ : ℝ) = n * R.Re.deg := by exact_mod_cast R.δ_eq
  have hδ0 : (M.δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M.δ_pos.ne'
  have hn0 : (n : ℝ) ≠ 0 := fun h => hδ0 (by rw [hδ, h, zero_mul])
  have hd0 : (R.Re.deg : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.Re.deg_pos.ne'
  have hk0 : (M.kA : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M.kA_pos.ne'
  have hT : ∀ w : Fin (dimFl Ψ N) → Option (Ψ × Fin N),
      M.geoMono (∑ j, Finsupp.single (w j) 1) =
        (∑ v : Fin (dimFl Ψ N) → Option (Ψ × Fin N),
          (∏ i, (RealGeo.lineCoef (w i) (v i) : ℝ)) * (R.Re.deg * S.degNum v)) /
          ((M.δ : ℝ) * (M.kA : ℝ) ^ (∑ j, Finsupp.single (w j) (1 : ℕ)) none) := by
    intro w
    rw [RealGeo.geoMono_word hI M R.Re.R w, ← Cmp.mInt_combLine_eq R.Re fun j => RealGeo.lineCoef (w j)]
    congr 1
    exact Cmp.mInt_potOf_eq_of_deg R.Re.R (fun j => RealGeo.line_smooth M _)
      (fun j => Cmp.isSmoothHerm_combLine R.Re.ref_smooth _) fun j => RealGeo.line_deg R _
  have heval : eval (PB.gapS (fun x => lam x.1 x.2) (s / M.kA)) S.degPoly =
      ∑ v, S.degNum v * ∏ j, PB.gapS (fun x => lam x.1 x.2) (s / M.kA) (v j) := by
    simp [PB.AnSys.degPoly, PB.formPoly]
  have hg : ∀ v : Fin (dimFl Ψ N) → Option (Ψ × Fin N),
      ∏ j, PB.gapS (fun x => lam x.1 x.2) (s / M.kA) (v j) =
        ∑ w : Fin (dimFl Ψ N) → Option (Ψ × Fin N),
          (∏ j, M.coef lam s (w j)) * ∏ j, (RealGeo.lineCoef (w j) (v j) : ℝ) := by
    intro v
    simp_rw [← RealGeo.sum_coef_lineCoef]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun w _ => Finset.prod_mul_distrib
  rw [RealGeo.linA_eq, RealGeo.geoFun_pow, heval, Finset.mul_sum]
  calc _ = ∑ w : Fin (dimFl Ψ N) → Option (Ψ × Fin N), ∑ v : Fin (dimFl Ψ N) → Option (Ψ × Fin N),
          S.degNum v * ((∏ j, M.coef lam s (w j)) * ∏ j, (RealGeo.lineCoef (w j) (v j) : ℝ)) :=
        Finset.sum_congr rfl fun w _ => by
          rw [hT, RealGeo.prod_coef, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [hδ]
          have hp : (M.kA : ℝ) ^ (∑ j, Finsupp.single (w j) (1 : ℕ)) none ≠ 0 := pow_ne_zero _ hk0
          field_simp
    _ = ∑ v : Fin (dimFl Ψ N) → Option (Ψ × Fin N), ∑ w : Fin (dimFl Ψ N) → Option (Ψ × Fin N),
          S.degNum v * ((∏ j, M.coef lam s (w j)) * ∏ j, (RealGeo.lineCoef (w j) (v j) : ℝ)) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hg, Finset.mul_sum]
end GlobalTheory.CompanionTheory.Ar.Top
