-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_TpIntegrandLimit_proof_3a2a73b92242
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:43:44.693193+00:00
-- url     : https://prove2.me/submissions/2b64a23c-d8c5-4fab-8efd-0c7f82cfe64a

import Mathlib
import Definitions.hex_38.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTpIntegrandLimit
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_1f.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryPtsNull
import Definitions.hex_d9.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLimits
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_60.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTpIntegrandLimit
import Theorems.hex_d5.hex_48.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentSetting_wSt_eq_9c2559adcfb8
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_0d.hex_be.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BoundedRegularisationSetting_bregWeight_bounds_c90046cb5c90
import Theorems.hex_0e.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BoundedRegularisationSetting_tendsto_bregWeight_2c3fddab267a
import Theorems.hex_cb.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_CxModel_exists_bound_log_ratio_32a8ceda29e6
import Theorems.hex_d2.hex_01.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LogLogRegularisationSetting_continuous_regWeight_65678bedda86
import Theorems.hex_8a.hex_06.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_continuousOn_log_ratio_4cded27f8e52
import Theorems.hex_8f.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_exists_Ioo_of_eventually_nhdsGT_b289e5708278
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
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Set
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace TpIntegrandLimit
theorem _root_.solution (hBd : BoundaryPtsNull.Statement) :
    TpIntegrandLimit.Statement := by
  intro II Ψ _ _ K _ ι _ Ω _ _ E _ _ D O Lt _ _ _ X B p q hq
  have hdeg : X.S'.ref.a = X.S.ref.a := by rw [X.S'.ref_deg, X.S.ref_deg]; rfl
  obtain ⟨CL, hCL⟩ := X.M.exists_bound_log_ratio X.S'.ref X.S.ref hdeg X.S'.ref_smooth X.S.ref_smooth
  have hLc : ContinuousOn (fun z => Real.log (X.S'.ref.h z) - Real.log (X.S.ref.h z))
      (mcPts (mCoordIdeal D.y)) :=
    (continuousOn_log_ratio X.S'.ref X.S.ref X.S'.ref_smooth X.S.ref_smooth).mono fun z hz => hz.1
  obtain ⟨Cb, hBev⟩ := X.S'.bregWeight_bounds X.S'_tied
  obtain ⟨t₁, ht₁, hreg⟩ := exists_Ioo_of_eventually_nhdsGT (X.S.continuous_regWeight X.S_tied)
  obtain ⟨s₀, hs₀, hbreg⟩ := exists_Ioo_of_eventually_nhdsGT hBev
  refine ⟨t₁ / 2, by linarith, fun t ht0 ht => ?_⟩
  have hrc : Continuous (X.S.regWeight t) := hreg t ht0 (by linarith)
  obtain ⟨Cr, hCr⟩ := (isCompact_univ : IsCompact (univ : Set X.M.Xc)).exists_bound_of_continuousOn
    hrc.continuousOn
  refine ⟨D.Bd, CL + Cb + Cr, s₀, hs₀, hBd II Ψ K ι Ω E D, fun t' ht' ht's => ⟨fun z hz => ?_, ?_⟩,
    fun z hz hzN => ?_⟩
  · rw [X.wSt_eq B p q hq t t' hz]
    have e1 := abs_le.1 (hCL z hz)
    have e2 := abs_le.1 ((hbreg t' ht' ht's).1 (X.M.proj z))
    have e3 := abs_le.1 (by simpa [Real.norm_eq_abs] using hCr (X.M.proj z) (mem_univ _))
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  · have hcont : ContinuousOn (fun z => (Real.log (X.S'.ref.h z) - Real.log (X.S.ref.h z)) +
        X.S'.bregWeight t' (X.M.proj z) - X.S.regWeight t (X.M.proj z)) (mcPts (mCoordIdeal D.y)) :=
      (hLc.add ((hbreg t' ht' ht's).2.comp_continuousOn X.M.cont)).sub (hrc.comp_continuousOn X.M.cont)
    exact (hcont.mono sdiff_subset).congr fun z hz => X.wSt_eq B p q hq t t' hz.1
  · have heq : (fun t' => X.wSt B p q t t' z) = fun t' =>
        (Real.log (X.S'.ref.h z) - Real.log (X.S.ref.h z)) + X.S'.bregWeight t' (X.M.proj z) -
          X.S.regWeight t (X.M.proj z) :=
      funext fun t' => X.wSt_eq B p q hq t t' hz
    rw [heq]
    have hXo : z ∈ D.Xo ∩ mcPts (mCoordIdeal D.y) := ⟨⟨hz, hzN⟩, hz⟩
    have hlim := X.S'.tendsto_bregWeight X.S'_tied (X.M.proj z)
    rw [X.S'.ph_eq z hXo] at hlim
    have := (hlim.const_add (Real.log (X.S'.ref.h z) - Real.log (X.S.ref.h z))).sub_const
      (X.S.regWeight t (X.M.proj z))
    convert this using 2
    ring
end TpIntegrandLimit
end GroundTheory.Heights₂.Heights.LowerBoundFree
