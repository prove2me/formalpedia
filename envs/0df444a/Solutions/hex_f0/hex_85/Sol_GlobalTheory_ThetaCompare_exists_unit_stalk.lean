-- Prove2me | solution 1 for GlobalTheory.ThetaCompare.exists_unit_stalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:45:14.778219+00:00
-- url     : https://prove2.me/submissions/91e4d642-5395-4ed4-a849-d56b9b86e2aa

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Theorems.hex_a3.hex_f2.Thm_GlobalTheory_ThetaCompare_sval_twist
import Theorems.hex_68.hex_95.Thm_GlobalTheory_ThetaCompare_sval_valueAt
import Theorems.hex_4e.hex_b0.Thm_GlobalTheory_ThetaCompare_sval_smul
import Theorems.hex_96.hex_b9.Thm_GlobalTheory_ThetaCompare_pt_snd
import Theorems.hex_f1.hex_d8.Thm_GlobalTheory_ThetaCompare_pt_translT
import Theorems.hex_f1.hex_0b.Thm_GlobalTheory_ThetaCompare_pt_mulT
import Theorems.hex_4e.hex_6c.Thm_GlobalTheory_ThetaCompare_frame_pow
import Theorems.hex_5a.hex_b1.Thm_GlobalTheory_ThetaCompare_torsFrame_pow
import Theorems.hex_da.hex_27.Thm_GlobalTheory_ThetaCompare_exists_unit_of_gen
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_CommutatorPairing_exists_ratio
import Theorems.hex_64.hex_0e.Thm_GlobalTheory_SymLiftOdd_exists_ratio
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_c9.hex_d0.Thm_P2M_GlobalTheory_SymLiftOdd_comp_pow__fae19791c0f2
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_05.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sval_smul
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaCompare
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T : Over S}
open CommPairing
namespace GlobalTheory.ThetaCompare
theorem _root_.solution (hG : GlobalFnsSt) (P : PolAV S) {T : Over S} {m : ℕ} (hm : Odd m)
    {rig : LB.Gen (P.L.pull (eSec P.A))} (hrig : rig.IsGen) {th₁ : LB.Sec (LPow P.A P.L 1 T)}
    (h₁ : IsSecBasis _ (fun _ : Fin 1 => th₁)) {I : Type} {x p : I → (T ⟶ P.A)} (hx : ∀ i, x i ^ m = p i)
    {fr : ∀ i, LB.Gen (LB.LinComb P.L (Y := T.left) (K := Fin 1) (fun _ => (p i).left) (fun _ => 1))}
    (hfr : ∀ i, IsTorsFrame P rig m (p i) (fr i)) {t v : I → Γ(T.left, ⊤)}
    (ht : ∀ i, IsValueAt P.A P.L 1 th₁ (p i) (fr i) (t i)) (H : IsThetaPtOver P m x v) :
    ∃ c : Γ(T.left, ⊤)ˣ, ∀ i (y : T.left), ∃ ξ : (T.left.presheaf.stalk y)ˣ, ξ ^ (m ^ 2) = 1 ∧
      gs (𝟙 _) y ⊤ (v i) = gs (𝟙 _) y ⊤ c.val * ξ.val * gs (𝟙 _) y ⊤ (t i) := by
  obtain ⟨th, s₁, α, τ, U, s₂, w, u, hth, hα, hτ, hs₁, hU, hs₂, hw, hv⟩ := H
  obtain ⟨r, hr⟩ := exists_unit_of_gen hth h₁
  obtain ⟨d, hd⟩ := CommutatorPairing.exists_ratio P.isLB (fun V _ h => by
      have e₀ : (ptSecT P.A (1 : T ⟶ P.A)).left ≫ (snd T P.A).left = (1 : T ⟶ P.A).left := by
        rw [← Over.comp_left, pt_snd]
      have e₁ : (ptSecT P.A (1 : T ⟶ P.A)).left ≫ (snd T P.A ^ m).left = (1 : T ⟶ P.A).left := by
        rw [← Over.comp_left, SymLiftOdd.comp_pow', pt_snd, one_pow]
      have e₂ : T.hom ≫ eSec P.A = (1 : T ⟶ P.A).left := rfl
      refine (Fintype.prod_sum_type _).trans ?_
      simp only [Fin.prod_univ_two, Fin.prod_univ_one, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, e₀, e₁, Finset.univ_unique, Finset.prod_singleton]
      rw [e₂, zpow_neg, inv_mul_cancel_right])
    (𝟙 T.left) (𝟙 _) (Category.id_comp _) (fun a => ⟨a, by simp⟩)
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.pullGen_isGen _ _ _ _ hα (ptSecT P.A 1).left)
      (DVR.pullGen_isGen _ _ _ _ hrig T.hom)) hτ
  refine ⟨u * r * d, fun i y => ?_⟩
  choose J hJ using fun χ : T.left ⟶ P.A.left => exists_chart P.isLB (χ y)
  replace hJ : Good P.L y J := hJ
  have hxi : x i ^ (m ^ 2) = 1 := by rw [sq, pow_mul, hx, (hfr i).1]
  have a₁ := frame_pow hG P hm hα hxi (hU i) hJ
  have a₂ := torsFrame_pow hG P hα (hfr i) hJ
  have a₃ := hd _ (𝟙 _) y J hJ
  rw [val_mul hJ, val_pull hJ, val_pull hJ, Category.id_comp, Category.id_comp, Category.id_comp] at a₃
  rw [hx] at a₁
  have b₁ := sval_valueAt (hw i) hJ
  have b₂ := sval_twist (hs₂ i) (ptSecT P.A 1).left hJ
  have b₃ := sval_twist hs₁ (ptSecT P.A (x i)).left hJ
  have b₄ := sval_smul hr (p i) hJ
  have b₅ := sval_valueAt (ht i) hJ
  rw [pt_translT, _root_.mul_one, congrArg (ptSecT P.A) (hU i).pt_eq, b₃, b₁, pt_mulT, hx, b₄, b₅] at b₂
  refine ⟨tval (U i) (ptSecT P.A 1).left y J * val α (ptSecT P.A (x i)).left y J * val (fr i) (𝟙 _) y J *
    (val τ (𝟙 _) y J)⁻¹ * (gm (𝟙 _) y ⊤ d)⁻¹, ?_, ?_⟩
  · apply Additive.ofMul.injective
    replace a₁ := congrArg Additive.ofMul a₁
    replace a₂ := congrArg Additive.ofMul a₂
    replace a₃ := congrArg Additive.ofMul a₃
    simp only [ofMul_mul, ofMul_pow, ofMul_inv, ofMul_one] at a₁ a₂ a₃ ⊢
    linear_combination (norm := module) a₁ + a₂ + (m ^ 2) • a₃
  · rw [hv, gs_mul _ y ⊤ trivial, Units.val_mul, Units.val_mul, gs_mul _ y ⊤ trivial, gs_mul _ y ⊤ trivial,
      gs_unit _ y ⊤ trivial d, (Units.eq_mul_inv_iff_mul_eq _).2 b₂]
    have key : ∀ u r d d' f a e τ' t : T.left.presheaf.stalk y, d * d' = 1 →
        u * (f * (a * (r * (t * e))) * τ') = u * r * d * (f * a * e * τ' * d') * t := fun u r d d' f a e τ' t h => by
      linear_combination (-(u * r * f * a * e * τ' * t)) * h
    exact key _ _ _ _ _ _ _ _ _ (gm (𝟙 _) y ⊤ d).mul_inv
end GlobalTheory.ThetaCompare
