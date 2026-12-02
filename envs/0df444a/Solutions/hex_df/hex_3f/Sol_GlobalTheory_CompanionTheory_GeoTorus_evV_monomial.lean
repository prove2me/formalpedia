-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GeoTorus.evV_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:24:15.120828+00:00
-- url     : https://prove2.me/submissions/863b9f21-89f2-450e-a8a7-23b90ad4053c

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_7b.hex_25.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassGenus
import Definitions.hex_90.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusMonomialEvalCompat
import Theorems.hex_b0.hex_c1.Thm_GlobalTheory_CompanionTheory_GeoTorus_evV_mul_cross
import Theorems.hex_7e.hex_a3.Thm_GlobalTheory_CompanionTheory_GeoTorus_mk_prod_pow
import Theorems.hex_44.hex_d4.Thm_GlobalTheory_CompanionTheory_GeoTorus_sum_bS
import Theorems.hex_7a.hex_c5.Thm_GlobalTheory_CompanionTheory_GeoTorus_yS_pow
import Theorems.hex_62.hex_72.Thm_GlobalTheory_CompanionTheory_GeoTorus_mono_mem
import Theorems.hex_90.hex_35.Thm_CrystallineSemistableComparison_Pb_yS_mem
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_e0.hex_ef.Thm_GroundTheory_Arith_SchemeCoh_divisorEquiv_apply_toPlace
import Theorems.hex_6a.hex_05.Thm_GroundTheory_Arith_SchemeCoh_placeEquiv_apply
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.divisorEquiv_apply_toPlace
attribute [local simp] GroundTheory.Arith.SchemeCoh.placeEquiv_apply
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoTorus
variable {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ}
namespace GlobalTheory.CompanionTheory.GeoTorus
theorem _root_.solution {d e : ℕ} (i : X ⟶ PSpace K N) (y : Fin (d + 1) → MvPolynomial (Fin (N + 1)) K)
    (hy : ∀ k, (y k).IsHomogeneous e) {V : X.Opens} (hV : V ≤ ⨅ k, i ⁻¹ᵁ Proj.basicOpen (grK K N) (y k))
    (S : Finset (Fin (d + 1))) (hS : V ≤ i ⁻¹ᵁ Proj.basicOpen (grK K N) (yS y S))
    (ht : ∀ k, IsUnit (tV i y hy V hV k)) {j : ℕ} (α : Fin (d + 1) → ℕ) (hα : ∑ k, α k = j * S.card)
    (h : ∏ k, y k ^ α k ∈ grK K N (j • (S.card * e))) :
    evV i (yS y S) V hS (HomogeneousLocalization.Away.mk (grK K N) (yS_mem y hy S) j (∏ k, y k ^ α k) h) =
      tpow (fun k => (ht k).unit) (fun k : Fin d => (α k.succ : ℤ) - (bS S j k.succ : ℤ)) := by
  have h0 : y 0 ∈ grK K N e := (MvPolynomial.mem_homogeneousSubmodule e (y 0)).2 (hy 0)
  have hV0 : V ≤ i ⁻¹ᵁ Proj.basicOpen (grK K N) (y 0) :=
    hV.trans (iInf_le (fun k => i ⁻¹ᵁ Proj.basicOpen (grK K N) (y k)) 0)
  have hy1 : ∀ k, y k ∈ grK K N (1 • e) := fun k => by
    simpa using (MvPolynomial.mem_homogeneousSubmodule e (y k)).2 (hy k)
  have one : HomogeneousLocalization.Away.mk (grK K N) h0 1 (y 0) (hy1 0) = 1 := by
    apply HomogeneousLocalization.val_injective
    simp [Localization.mk_self]
  have A2 : ∀ (γ : Fin (d + 1) → ℕ) (hγ : ∑ k, γ k = j * S.card)
      (h' : ∏ k, y k ^ γ k ∈ grK K N ((j * S.card) • e)),
      evV i (y 0) V hV0 (HomogeneousLocalization.Away.mk (grK K N) h0 (j * S.card) (∏ k, y k ^ γ k) h') =
        ∏ k : Fin d, tV i y hy V hV k ^ γ k.succ := by
    intro γ hγ h'
    rw [mk_prod_pow h0 y hy1 γ hγ h', map_prod, Fin.prod_univ_succ]
    simp only [map_pow, one, map_one, one_pow, one_mul]
    rfl
  have hu' : ∏ k, y k ^ α k ∈ grK K N ((j * S.card) • e) := mono_mem y hy α hα
  have hβ' : ∏ k, y k ^ bS S j k ∈ grK K N ((j * S.card) • e) := mono_mem y hy _ (sum_bS S j)
  have hfn : yS y S ^ j ∈ grK K N ((j * S.card) • e) := by rw [yS_pow]; exact hβ'
  have A1 := evV_mul_cross i (yS_mem y hy S) h0 V hS hV0 h hu' hfn
  have A3 : evV i (y 0) V hV0 (HomogeneousLocalization.Away.mk (grK K N) h0 (j * S.card) (yS y S ^ j) hfn) =
      ∏ k : Fin d, tV i y hy V hV k ^ bS S j k.succ := by
    rw [← A2 _ (sum_bS S j) hβ']
    simp only [yS_pow]
  rw [A2 α hα hu', A3] at A1
  let U : Γ(X, V)ˣ := ∏ k : Fin d, (ht k).unit ^ bS S j k.succ
  have hU : (U : Γ(X, V)) = ∏ k : Fin d, tV i y hy V hV k ^ bS S j k.succ := by
    simp [U, Units.coe_prod]
  rw [← hU] at A1
  refine (Units.mul_left_inj U).1 ?_
  rw [A1, tpow, ← Units.val_mul]
  simp only [U]
  rw [← Finset.prod_mul_distrib, Units.coe_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [zpow_sub, zpow_natCast, zpow_natCast, inv_mul_cancel_right]
  simp
end GlobalTheory.CompanionTheory.GeoTorus
