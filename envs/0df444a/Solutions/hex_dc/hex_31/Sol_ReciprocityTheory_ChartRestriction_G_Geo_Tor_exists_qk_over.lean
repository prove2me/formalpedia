-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_qk_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:47:18.572711+00:00
-- url     : https://prove2.me/submissions/6a04af07-89b5-43ab-b9ab-76399a6c8145

import Definitions.hex_8f.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MoveQkCore
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
import Theorems.hex_f9.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Ex_pow_b
import Theorems.hex_c2.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Ex_mul_const
import Theorems.hex_50.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Ex_const_pow
import Theorems.hex_02.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Mult_pow
import Theorems.hex_28.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_mult
import Theorems.hex_32.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_root
import Theorems.hex_b7.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStk_surj
import Theorems.hex_b9.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_qk
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_74.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tau_mul
import Theorems.hex_b4.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tau_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {y : (TF (R := R) F).left} {J : ((TF (R := R) F).left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L y J)
include hJ
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution [IsAlgClosed F] (hB : D.TauBimult) {n : ℕ} (hn : 0 < n) (z : D.X) (b : TF (R := R) F ⟶ D.P.A)
    (hb : b ^ n = cP D _ z) : ∃ q : QkPt D F n, q.y = z ∧ q.g.b = b := by
  have C := isCub_cubV D.cub (T := TF (R := R) F) hJ
  obtain ⟨v, m⟩ := exists_mult C (cPoint_add D (TF (R := R) F)) b
  have mp := m.pow (h := C) (cPoint_add D _) n
  have sy := tau_symm (D := D) (𝟙 (TF (R := R) F)) hJ
  obtain ⟨ro, hro, hron⟩ := exists_root (n := n) (fun u => by
      obtain ⟨f, hf⟩ := toStk_surj (F := F) y u.val
      obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq f hn
      have r0 : r ≠ 0 := fun h => u.ne_zero (hf.symm.trans (by rw [h, zero_pow hn.ne', map_zero]))
      exact ⟨Units.map (toStk (F := F) y).toMonoidHom (Units.mk0 r r0), Units.ext ((map_pow (toStk (F := F) y) r n).symm.trans hf)⟩)
    (fun χ => (ix (𝟙 _) hJ z χ).u * (((⟨b, v χ⟩ : Ex C (cP D _ χ)) ^ n).u)⁻¹) fun χ χ' => by
      have a₁ := congrArg Additive.ofMul (mp.2 χ χ')
      have a₂ := congrArg Additive.ofMul (tau_mul (𝟙 (TF (R := R) F)) hJ hB χ χ' z)
      rw [hb] at a₁
      apply Additive.ofMul.injective
      simp only [ix, sy z, ofMul_mul, ofMul_inv] at a₁ a₂ ⊢
      linear_combination (norm := abel) a₂ - a₁
  have ro0 : ro 0 = 1 := mul_eq_left.1 ((hro 0 0).symm.trans (by rw [add_zero]))
  obtain ⟨q, h₁, h₂, -⟩ := exists_qk hJ (n := n) z b (fun χ => v χ * ro χ) ⟨by simp only [m.1, ro0, _root_.mul_one], fun χ χ' => by
    beta_reduce
    rw [hro, mul_right_comm, m.2, _root_.mul_mul_mul_comm]⟩ fun χ => by
      rw [← Ex.mul_const (h := C) ⟨b, v χ⟩, mul_pow, Ex.const_pow, Ex.mul_const, hron]
      exact Ex.ext ((Ex.pow_b _ _).trans hb) (mul_mul_inv_cancel'_right _ _)
  exact ⟨q, h₁, h₂⟩
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
