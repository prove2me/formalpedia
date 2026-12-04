-- Prove2me | solution 1 for GlobalTheory.TorsCoord.eq_zero_of_smul_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:20.337312+00:00
-- url     : https://prove2.me/submissions/82270bac-427c-49ce-bf6a-d895d35ce96a

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_e2.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionSectionCoordsThetaTimesRoots
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_45.hex_10.Thm_GlobalTheory_LBGerm_gs_zero
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_ThetaAct_sv_smul
import Theorems.hex_0f.hex_9c.Thm_GlobalTheory_ThetaCoord_lift_fst_left
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_ThetaCoord_sv_act
import Theorems.hex_50.hex_9f.Thm_GlobalTheory_ThetaCoord_sv_mulPull
import Theorems.hex_37.hex_ba.Thm_GlobalTheory_ThetaCoord_sv_of_isValueAt
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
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
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.TorsCoord
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ThetaCoord GlobalTheory.CommPairing GlobalTheory.GlobalLift GlobalTheory.VVRank
variable {S : Scheme.{0}} {T T' : Over S}
namespace GlobalTheory.TorsCoord
theorem _root_.solution (P : PolAV S) {n : ℕ} {I : Type} {x : I → (T ⟶ P.A)} {v : I → Γ(T.left, ⊤)}
    (H : IsThetaPtOver P n x v) (hv : Ideal.span (Set.range v) = ⊤) {th₀ : LB.Sec (LPow P.A P.L 1 T)}
    (h₀ : IsGenSec P.A P.L 1 th₀) {c : Γ(T.left, ⊤)} (hc : c • SecM.ofSec P.A th₀ = 0) : c = 0 := by
  have hL := P.isLB
  obtain ⟨th, s₁, α, τ, U, s₂, w, u, -, hα, hτ, hs₁, hU, hs₂, hw, hvw⟩ := H
  obtain ⟨r, hr⟩ := h₀ th
  have e : SecM.ofSec P.A th = r • SecM.ofSec P.A th₀ := Subtype.ext (funext hr)
  have hc' : c • SecM.ofSec P.A th = (0 : Γ(T.left, ⊤)) • SecM.ofSec P.A th := by
    rw [zero_smul, e, smul_comm, hc, smul_zero]
  have key : ∀ i, c * w i = 0 := fun i => fn_ext fun z _ => by
    choose J hJ using fun χ : T.left ⟶ P.A.left => exists_chart hL (χ z)
    replace hJ : Good P.L z J := hJ
    have a₃ := ThetaAct.sv_smul c (SecM.ofSec P.A th) (lift (𝟙 T) (x i ^ n)).left z hJ
    rw [hc', ThetaAct.sv_smul _ _ _ _ hJ, lift_fst_left, LBGerm.gs_zero _ z ⊤ trivial, zero_mul] at a₃
    replace a₃ : 0 = gs (𝟙 T.left) z ⊤ c * sv P.A th (lift (𝟙 T) (x i ^ n)).left z J := a₃
    have b₁ := sv_act (hU i).pt_eq (hs₂ i) (𝟙 T) hJ 1
    have b₂ := sv_mulPull hs₁ (𝟙 T) hJ (x i)
    have b₃ := sv_of_isValueAt (hw i) (𝟙 T) hJ
    rw [Category.id_comp, _root_.mul_one] at b₁
    rw [Category.id_comp] at b₃
    rw [b₃, b₂] at b₁
    simp only [Over.id_left] at b₁
    refine (Units.mul_left_inj (val τ (𝟙 T.left) z J)).1 ?_
    rw [gs_mul _ _ ⊤ trivial, LBGerm.gs_zero _ z ⊤ trivial, zero_mul, _root_.mul_assoc, b₁, mul_left_comm,
      mul_left_comm (gs _ z ⊤ c), ← a₃, mul_zero, mul_zero]
  have : Ideal.span (Set.range v) ≤ (Submodule.span Γ(T.left, ⊤) {c}).annihilator := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    refine (Submodule.mem_annihilator_span_singleton _ _).2 ?_
    rw [hvw, smul_eq_mul, _root_.mul_assoc, mul_comm (w i), key, mul_zero])
  rw [hv] at this
  simpa using (Submodule.mem_annihilator_span_singleton c 1).1 (this trivial)
end GlobalTheory.TorsCoord
