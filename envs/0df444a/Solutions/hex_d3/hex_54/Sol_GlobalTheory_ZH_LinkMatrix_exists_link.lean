-- Prove2me | solution 1 for GlobalTheory.ZH.LinkMatrix.exists_link
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:03:25.069485+00:00
-- url     : https://prove2.me/submissions/0c096c8c-fec1-471c-9bc3-eb19da076b26

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_d8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleAdaptedBasisLinkMatrix
import Theorems.hex_a5.hex_e2.Thm_P2M_GlobalTheory_ZH_LinkMatrix_gs_sum__3c81a7c8c762
import Theorems.hex_51.hex_8a.Thm_GlobalTheory_ZH_LinkMatrix_constVal_eq
import Theorems.hex_c7.hex_6e.Thm_GlobalTheory_ZH_LinkMatrix_constRing_valR
import Theorems.hex_02.hex_05.Thm_GlobalTheory_ZH_LinkMatrix_exists_comb
import Theorems.hex_b3.hex_e3.Thm_GlobalTheory_ZH_LinkMatrix_linearIndependent_generic
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_aa.hex_27.Thm_GlobalTheory_Descent_linearIndependent_iff
import Theorems.hex_11.hex_65.Thm_GlobalTheory_EmbPull_mem_wchart_of_eq
import Theorems.hex_ab.hex_85.Thm_GlobalTheory_GenericGenerated_gs_secOfIso
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_GenericSectionBasis_exists_comb
import Theorems.hex_06.hex_76.Thm_GlobalTheory_GenericSectionBasis_exists_inv_iso
import Theorems.hex_9c.hex_8d.Thm_GlobalTheory_GenericSectionBasis_iso_pow
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_dc.hex_5c.Thm_GlobalTheory_PushInv_gs_smul
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_30.hex_cd.Thm_GlobalTheory_SegreCoord_exists_comb
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_55.hex_05.Thm_P2M_GlobalTheory_FieldBaseChange_gs_zero__47fb152d3439
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_01.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_iso_linComb
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.LinkMatrix
open GlobalTheory.VVRank GlobalTheory.EmbPull GlobalTheory.FieldBaseChange
namespace GlobalTheory.ZH.LinkMatrix
theorem _root_.solution : GlobalTheory.UT.LL → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (l : u.Lab) (σ : S.J → (u.H S.N).Sec) (cls : S.J → u.D.toPre.X) (f : S.J → ∀ α, u.D.toPre.SecB S.N α), u.Basis l S.N σ cls f → ∃ b : Matrix S.J S.J (FractionRing u.V), b.det ≠ 0 ∧ u.Link σ b := by
  intro hL o Ω _ _ _ _ S ρ p _ y₀ u l σ cls f ⟨_, b₂, _, b₄, b₅, b₆, b₇⟩
  have hN : 1 ≤ S.N := by
    rw [ρ.N_eq]
    exact Nat.one_le_pow _ _ (pow_pos ρ.n_prime.pos _)
  have li := linearIndependent_generic u.U S.N hN σ f cls b₄ b₅ (fun i i₀ h => SecOver.ext _ _ fun j =>
    b₆ i (cls i₀) (fun m hm => h (b₂ i₀ i ⟨m, hm⟩).symm) j) b₇
  have e₁ : u.U.gen.inv.left ≫ u.U.gen.hom.left = 𝟙 _ := congrArg (fun q => q.left) u.U.gen.inv_hom_id
  have e₂ : u.U.gen.hom.left ≫ u.U.gen.inv.left = 𝟙 _ := congrArg (fun q => q.left) u.U.gen.hom_inv_id
  let gn : pullback u.G.hom (jK u.V) ⟶ u.A.A.left := u.U.gen.hom.left
  let π : pullback u.G.hom (jK u.V) ⟶ Sp (FractionRing u.V) := pullback.snd u.G.hom (jK u.V)
  let q : pullback u.G.hom (jK u.V) ⟶ u.G.left := pullback.fst u.G.hom (jK u.V)
  have : IsIso gn := ⟨⟨u.U.gen.inv.left, e₂, e₁⟩⟩
  have H₀ : IsPullback gn π u.A.A.hom (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(Over.w u.U.gen.hom).trans (Category.comp_id _).symm⟩
  have H : IsPullback (gn ≫ u.φ) π ρ.P.A.hom (spMap u.yK) := by
    have := H₀.paste_horiz u.cart.1
    rwa [Category.id_comp] at this
  obtain ⟨h, hh, hc⟩ := exists_comb hL.2.1.secBaseChangeAny ρ.P S.N hN ρ.s (fun t => (ρ.s_basis t).exists) u.yK H
  let M₁ := LB.LinComb u.U.LG.L (K := Fin 1) (fun _ => q) (fun _ => (S.N : ℤ))
  let M₂ := LB.LinComb ρ.P.L (K := Fin 1) (fun _ => gn ≫ u.φ) (fun _ => (S.N : ℤ))
  have l₁ : M₁.IsLB := DVR.linComb_isLB _ u.U.LG.isLB _ _
  have l₂ : M₂.IsLB := DVR.linComb_isLB _ ρ.P.isLB _ _
  obtain ⟨w, hw⟩ : LBIso M₁ M₂ := by
    obtain ⟨w₀, hw₀⟩ := u.lb
    exact LBIso.trans l₁ (DVR.linComb_isLB _ u.A.isLB _ _) l₂
      (GlobalTheory.GenericSectionBasis.iso_pow gn u.U.gen.inv.left e₁ e₂ q u.U.ext S.N)
      (iso_linComb ((isGen_iff w₀).1 hw₀) (fun _ : Fin 1 => gn) (fun _ => (S.N : ℤ)))
  obtain ⟨w', hw', hww⟩ := GlobalTheory.GenericSectionBasis.exists_inv_iso w hw
  let σK : S.J → SecOver π M₁ := fun i => genericSec u.U.toUnifPre S.N (σ i)
  choose b hb using fun i => hc (DVR.secOfIso (σK i) hw' l₂ l₁)
  have key : ∀ (i) (Z : Scheme.{0}) (r : Z ⟶ pullback u.G.hom (jK u.V)) (z : Z) (a₁ : M₁.ι) (a₂ : M₂.ι),
      r z ∈ M₁.U a₁ → r z ∈ M₂.U a₂ →
      (gm r z ((LB.div M₂ M₁).U (a₂, a₁)) (w.s (a₂, a₁))).val * gs r z (M₁.U a₁) ((σK i).f a₁) =
        ∑ j, constRing (r ≫ π) z (b i j) *
          gs (r ≫ h) z (LB.wchart ρ.P.L (fun _ => (snd (baseOver (Sp S.R)) ρ.P.A).left) a₂) ((ρ.s j).f a₂) := by
    intro i Z r z a₁ a₂ m₁ m₂
    have t₁ := GlobalTheory.GenericGenerated.gs_secOfIso w' (σK i) hw' l₂ l₁ a₂ a₁ r z ⟨m₂, m₁⟩
    rw [hww Z r z a₁ a₂ ⟨m₁, m₂⟩, inv_inv] at t₁
    simp only [← constVal_eq]
    exact t₁.symm.trans (hb i Z r z a₂ m₂)
  refine ⟨Matrix.of b, fun hdet => ?_, fun a v ⟨a', ha', l', c, hl', hv⟩ => ?_⟩
  · obtain ⟨c, hc₀, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    refine hc₀ (funext (Fintype.linearIndependent_iff.1 li c (SecOver.ext _ _ fun a₁ => fn_ext fun y hy => ?_)))
    obtain ⟨a₂, m₂⟩ := exists_chart l₂ y
    have t₁ : chartFun π M₁ a₁ (∑ i, c i • σK i) = ∑ i, c i • chartFun π M₁ a₁ (σK i) :=
      map_sum (chartLin π M₁ a₁) _ _
    refine (congrArg (gs (𝟙 _) y (M₁.U a₁)) t₁).trans ((gs_sum' _ y _ hy _).trans
      (Eq.trans ?_ (gs_zero' _ y _ hy).symm))
    refine (Finset.sum_congr rfl fun i _ => gs_smul π (𝟙 _) y (M₁.U a₁) hy (c i) _).trans ?_
    refine (Units.mul_right_eq_zero (gm (𝟙 _) y ((LB.div M₂ M₁).U (a₂, a₁)) (w.s (a₂, a₁)))).1 ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun i _ => (mul_left_comm _ _ _).trans
      (congrArg₂ (· * ·) (constVal_eq _ _ _) (key i _ (𝟙 _) y a₁ a₂ hy m₂))).trans ?_
    simp only [Finset.mul_sum, ← _root_.mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∑ i, c i * b i j = 0 := congrFun hc j
    rw [← Finset.sum_mul, ← map_sum, this, map_zero, zero_mul]
  · let r : Sp (PadicAlgCl p) ⟶ pullback u.G.hom (jK u.V) := a.left
    let z : Sp (PadicAlgCl p) := IsLocalRing.closedPoint (PadicAlgCl p)
    have s₁ : a' ≫ (snd (baseOver (Sp S.R)) ρ.P.A).left = (r ≫ h) ≫ (snd (baseOver (Sp S.R)) ρ.P.A).left := by
      rw [Category.assoc, hh]; exact ha'
    obtain rfl : a' = r ≫ h :=
      (cancel_mono (pullback.snd (𝟙 (Sp S.R)) ρ.P.A.hom)).1 s₁
    obtain ⟨a₁, m₁⟩ := exists_chart l₁ (r z)
    have m₂ : r z ∈ M₂.U l' := mem_wchart_of_eq h (fun _ => hh) (r z) l' (hl' trivial)
    have m₃ : (r ≫ q) z ∈ (u.H S.N).U a₁ := (wchart_eq (fun _ => (Category.comp_id q).symm) a₁).le m₁
    have n₃ : ⊤ ≤ (r ≫ q) ⁻¹ᵁ (u.H S.N).U a₁ := (CrdCalc.top_le_iff _ _).2 m₃
    have m₄ : r z ∈ (LB.div M₂ M₁).U (l', a₁) := ⟨m₂, m₁⟩
    have n₄ : ⊤ ≤ r ⁻¹ᵁ (LB.div M₂ M₁).U (l', a₁) := (CrdCalc.top_le_iff _ _).2 m₄
    refine ⟨a₁, c * Units.map (CrdCalc.valHom r _ n₄).toMonoidHom (w.s (l', a₁)), n₃, fun i => ?_⟩
    apply (constRing (𝟙 (Sp (PadicAlgCl p))) z).injective
    have t₁ : constRing (𝟙 _) z (CrdCalc.valHom r _ n₄ (w.s (l', a₁)).val) =
        (gm r z ((LB.div M₂ M₁).U (l', a₁)) (w.s (l', a₁))).val := by
      rw [← CrdCalc.valR_eq, constRing_valR r _ n₄, gs_unit r z _ m₄]
    have t₂ : constRing (𝟙 _) z (valR (u.toG a) ((u.H S.N).U a₁) ((σ i).f a₁)) =
        gs r z (M₁.U a₁) ((σK i).f a₁) :=
      (constRing_valR (r ≫ q) _ n₃ _ z).trans (gs_pullFn (π := u.G.hom) (π' := π) pullback.condition
        (wchart_eq (fun _ => (Category.comp_id q).symm) a₁).le _ r z m₁).symm
    have t₃ : ∀ x, constRing (r ≫ π) z x = constRing (𝟙 _) z (algebraMap _ (PadicAlgCl p) x) := fun x => by
      have : r ≫ π = 𝟙 _ ≫ spMap (algebraMap (FractionRing u.V) (PadicAlgCl p)) :=
        (Over.w a).trans (Category.id_comp _).symm
      rw [this, ← constVal_eq, ← constVal_eq, constVal_specMap]
    rw [Units.val_mul, _root_.mul_assoc, map_mul, map_mul, t₂]
    refine Eq.trans ?_ (congrArg _ ((congrArg (· * _) t₁).trans (key i _ r z a₁ l' m₁ m₂))).symm
    rw [Finset.mul_sum, Matrix.mulVec, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hv j, map_mul, map_mul, t₃, mul_left_comm]
    exact congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl (constRing_valR (r ≫ h) _ hl' _ z))
end GlobalTheory.ZH.LinkMatrix
