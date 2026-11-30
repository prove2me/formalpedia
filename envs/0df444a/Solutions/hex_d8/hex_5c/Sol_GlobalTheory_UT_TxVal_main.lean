-- Prove2me | solution 1 for GlobalTheory.UT.TxVal.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:38:33.260903+00:00
-- url     : https://prove2.me/submissions/45790329-d31b-4a2b-9d65-7443547cbf88

import Mathlib
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_e7.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LiftOUnique
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTermsStatement
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_6b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsSymmetricFrameAndTerms
import Theorems.hex_67.hex_2e.Thm_GlobalTheory_UT_TxVal_genV_mul
import Theorems.hex_3e.hex_e6.Thm_GlobalTheory_UT_TxVal_genV_pull
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_UT_TxVal_genV_unique
import Theorems.hex_3a.hex_b6.Thm_GlobalTheory_UT_TxVal_exists_nu
import Theorems.hex_59.hex_e2.Thm_GlobalTheory_UT_TxVal_nsmul_b
import Theorems.hex_86.hex_66.Thm_GlobalTheory_UT_TxVal_comp_pow_left
import Theorems.hex_89.hex_cf.Thm_GlobalTheory_UT_TxVal_comp_one_left
import Theorems.hex_f7.hex_cf.Thm_GlobalTheory_UT_TxVal_prod_line
import Theorems.hex_f6.hex_75.Thm_GlobalTheory_T_valuations_torusPoints_frames_familyTerms
import Theorems.hex_7b.hex_f3.Thm_GlobalTheory_UT_CoefBasic_prod_line
import Theorems.hex_fd.hex_bf.Thm_GlobalTheory_UT_CoefVal_genV_unique
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_bc.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_bHom_apply
import Theorems.hex_cd.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_two_Q_eq
import Theorems.hex_3a.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_liftO
import Theorems.hex_21.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_y
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b7.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isAdd_iff
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_66.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isZero_iff
import Theorems.hex_52.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_gt
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.TxVal
open TWM TWO
namespace GlobalTheory.UT.TxVal
theorem _root_.solution : LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement → AllDV fun {V} _ _ _ {ϖ} hϖ D Q {F} _ _ {v} hv => (∀ (N : ℕ), 1 ≤ N → ∀ (p : QkPt D.toPre F N) w, TXFrame N p w → GenV hϖ hv w ((Q p.y : ℚ) / N)) ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (p : QkPt D.toPre F (m ^ 2)) w, TXFrame (m ^ 2) p w → ∀ (g' : GtPtF D.toPre F), GtPtF.IsNsmul m p.g g' → ∀ (κ : LB.Gen (kapLB D.toPre (𝟙 D.toPre.P.A ^ m) (m ^ 2) 1)), Normd κ → ∀ w' : Frm D.toPre F 1 g'.b, w'.IsGen → (∀ z J, Good D.toPre.P.L z J → val w (𝟙 _) z J * val κ p.g.b.left z J = val w' (𝟙 _) z J) → GenV hϖ hv w' ((Q p.y : ℚ) / (m ^ 2 : ℕ)) ∧ GtV hϖ hv g' (fun χ => (QForm.bOf D.toPre Q p.y χ : ℚ) / m) ∧ ∀ ϑ : Fam D.toPre F 1, NuGe D Q F v 1 ϑ 0 → ∀ χ, (((Q (m • χ + p.y) : ℚ) / (m ^ 2 : ℕ) : ℚ) : WithTop ℚ) ≤ v (coef ϑ g' w' χ) := by
  intro hLL h₁ h₂ h₃ h₄ V _ _ _ _ hc ϖ hϖ D Q hQ F _ _ _ v hv
  have CV := GlobalTheory.T.valuations_torusPoints_frames_familyTerms hLL h₁ h₂ h₃ h₄ V hc ϖ hϖ D Q hQ F v hv
  have hL := D.toPre.P.isLB
  have part1 : ∀ (N : ℕ), 1 ≤ N → ∀ (p : QkPt D.toPre F N) w, TXFrame N p w → GenV hϖ hv w ((Q p.y : ℚ) / N) := by
    intro N hN p w hw
    obtain ⟨r, hr, -⟩ := (CV p.g).2.1 N w hw.1
    obtain ⟨ν, hν⟩ := exists_nu hLL.1.mulPull D.toPre N
    obtain ⟨m, hm⟩ := exists_liftO hϖ hv p.g.b
    have hg := (CV p.g).2.2.2.2.1 N hN p p.y
    have e := genV_unique hL D.toPre.P.A.hom (fun U _ h => by
        refine (prod_sum₂ (K := Fin 2) (K' := Fin 2) (U := U) _ (prod_line p.g.b N h) (prod_line p.g.b N h)).trans
          (Eq.trans ?_ (prod_sum₂ (K := Fin 4) (K' := Fin 4) (U := U) _ (prod_gt p.g.b p.y h) rfl).symm)
        simp only [Sum.elim_inr, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          comp_pow_left, comp_one_left, Category.comp_id, cPoint_y]
        rw [pow_succ]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_zpow, ofMul_inv]
        module)
      (fun z J hJ => by
        rw [val_mul hJ, val_mul hJ, val_pull hJ, Category.id_comp, ← sq]
        exact hw.2.1 ν hν z J hJ)
      (genV_mul hr hr) (genV_mul hg (genV_pull ν hν.1 p.g.b.left m.left (congrArg (fun q => q.left) hm)))
    beta_reduce at e
    rw [← QForm.two_Q_eq hϖ D hQ] at e
    have : r = (Q p.y : ℚ) / N := by
      push_cast at e
      linear_combination e / 2
    exact this ▸ hr
  refine ⟨part1, fun m hm p w hw g' hg' κ hκ w' hw' hval => ?_⟩
  have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have A₁ : GenV hϖ hv w' ((Q p.y : ℚ) / (m ^ 2 : ℕ)) := by
    obtain ⟨r, hr, -⟩ := (CV g').2.1 1 w' hw'
    obtain ⟨b, hb⟩ := exists_liftO hϖ hv p.g.b
    have e := genV_unique hL D.toPre.P.A.hom (fun U _ h => by
        refine (prod_sum₂ (K := Fin 2) (K' := Fin 3) (U := U) _ (prod_line p.g.b (m ^ 2) h) rfl).trans
          (Eq.trans ?_ (prod_line g'.b 1 h).symm)
        simp only [Sum.elim_inr, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          comp_pow_left, comp_one_left, Category.comp_id, nsmul_b hg']
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_zpow]
        module)
      (fun z J hJ => by
        rw [val_mul hJ, val_pull hJ, Category.id_comp]
        exact hval z J hJ)
      (genV_mul (part1 _ hm2 p w hw) (genV_pull κ hκ.1 p.g.b.left b.left (congrArg (fun q => q.left) hb))) hr
    rw [add_zero] at e
    exact e ▸ hr
  have A₂ : GtV hϖ hv g' (fun χ => (QForm.bOf D.toPre Q p.y χ : ℚ) / m) := by
    have hg := (CV p.g).2.2.2.2.1 _ hm2 p
    obtain ⟨gs, g₀, gst, rfl⟩ := hg'
    have all : ∀ i : Fin (m + 1), GtV hϖ hv (gs i)
        (fun χ => (i : ℕ) * ((QForm.bOf D.toPre Q p.y χ : ℚ) / (m ^ 2 : ℕ))) := fun i => by
      induction i using Fin.induction with
      | zero =>
        obtain ⟨l, hl, ul⟩ := (CV (gs 0)).1
        obtain ⟨zb, zv⟩ := (isZero_iff _).1 g₀
        have hadd : (gs 0).IsAdd (gs 0) (gs 0) := (isAdd_iff _ _ _).2 ⟨by rw [zb, _root_.mul_one], fun χ y J hJ => by
          have C : IsCub (th D.toPre (T := TF (R := V) F) y J) := isCub_cubV D.toPre.cub hJ
          rw [zv χ y J hJ, zb, C.face₃]⟩
        have l0 : l = 0 := add_eq_left.1 (ul (l + l) ((CV (gs 0)).2.2.2.1 _ _ _ _ hadd hl hl))
        subst l0
        intro χ
        simpa using hl χ
      | succ i ih =>
        have := (CV (gs i.castSucc)).2.2.2.1 _ _ _ _ (gst i) ih hg
        intro χ
        have t := this χ
        simp only [Pi.add_apply, Fin.val_castSucc] at t
        rw [Fin.val_succ]
        convert t using 1
        push_cast
        ring
    intro χ
    have t := all (Fin.last m) χ
    rw [Fin.val_last] at t
    convert t using 1
    push_cast
    field_simp
  refine ⟨A₁, A₂, fun ϑ hϑ χ => ?_⟩
  have t := ((CV g').2.2.2.2.2.2 1 le_rfl w' ϑ hw').2 _ _ _ A₂ A₁ hϑ χ
  have q₁ : QForm.bOf D.toPre Q (m • χ) p.y = m * QForm.bOf D.toPre Q p.y χ := by
    rw [QForm.bOf_comm D (Q := Q), ← QForm.bHom_apply hϖ D hQ, map_nsmul, QForm.bHom_apply, nsmul_eq_mul]
  have q₂ : 2 * Q (m • χ) = m * m * (2 * Q χ) := by
    rw [QForm.two_Q_eq hϖ D hQ, QForm.two_Q_eq hϖ D hQ, ← QForm.bHom_apply hϖ D hQ, ← QForm.bHom_apply hϖ D hQ,
      map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul, nsmul_eq_mul, _root_.mul_assoc]
  have q₃ : Q (m • χ + p.y) = m * m * Q χ + m * QForm.bOf D.toPre Q p.y χ + Q p.y := by
    rw [← q₁]
    unfold QForm.bOf
    linarith
  convert t using 2
  rw [q₃]
  push_cast
  field_simp
  ring
end GlobalTheory.UT.TxVal
