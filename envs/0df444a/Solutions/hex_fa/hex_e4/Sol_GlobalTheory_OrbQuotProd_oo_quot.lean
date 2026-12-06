-- Prove2me | solution 1 for GlobalTheory.OrbQuotProd.oo_quot
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:25:53.915945+00:00
-- url     : https://prove2.me/submissions/68bfc00d-25eb-4263-9fc1-20b1db06f2de

import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
import Definitions.hex_f5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NGClosed
import Definitions.hex_7d.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyCut
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_51.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFlagUnipotentRadicalIsUnipotentStatement
import Definitions.hex_90.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentSubgroupUJHaarRightInvariantStatement
import Definitions.hex_21.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealOrbitalIntegralHsNormEqProdLocal
import Theorems.hex_42.hex_62.Thm_Formalism_L2_SG_RealObj_RankOneTensors_norm_tens
import Theorems.hex_e8.hex_ca.Thm_Formalism_L2_SG_TermOp_rankOneInnerOperator_apply
import Theorems.hex_43.hex_00.Thm_GlobalTheory_OrbQuotProd_continuous_rankOneOperator
import Theorems.hex_4b.hex_47.Thm_GlobalTheory_OrbQuotProd_hsNormSq_zero
import Theorems.hex_96.hex_9b.Thm_GlobalTheory_OrbQuotProd_hs_tens
import Theorems.hex_ae.hex_1a.Thm_GlobalTheory_OrbQuotProd_norm_rankOneInnerOperator
import Theorems.hex_ef.hex_f4.Thm_GlobalTheory_OrbQuotProd_quot_prod
import Theorems.hex_b7.hex_64.Thm_GlobalTheory_OrbQuotProd_stG_closed
import Theorems.hex_93.hex_a3.Thm_GlobalTheory_T_realPlaceFlagUnipotentRadical_isUnipotent
import Theorems.hex_d6.hex_70.Thm_GlobalTheory_T_unipotent_subgroup_UJ_haar_right_invariant
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.OrbQuotProd
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
open scoped InnerProductSpace NNReal
theorem solution : ∀ (D : D7) (X : HidaSetting D) (u u' : D.what₂.Word) (γ : X.B.I.Ginf) (μl νl : ∀ v, Measure (Formalism.REAL.UJ (X.B.I.ε v))) (ν : Measure X.B.I.Ginf), (∀ v, Formalism.L2.SG.RealObj.IsHaarLoc (Formalism.L2.SG.RealObj.StSet (Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.NLoc (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u))) (Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.NLoc (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u'))) (γ v)) (μl v)) → (∀ v, Formalism.L2.SG.RealObj.IsQuotLoc (μl v) (νl v)) → IsQuotMeasS X.B.I (Measure.pi μl) ν → (∀ v, ∀ s ∈ Formalism.L2.SG.RealObj.StSet (Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.NLoc (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u))) (Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.NLoc (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u'))) (γ v), ∀ x, Formalism.L2.SG.TermOp.rk1 (X.Wloc u v (s * x)) (X.Wloc u' v ((γ v)⁻¹ * (s * x))) = Formalism.L2.SG.TermOp.rk1 (X.Wloc u v x) (X.Wloc u' v ((γ v)⁻¹ * x))) → hsNormSq (haveI := FiniteDimensional.complete ℂ (X.Vpi u); Formalism.L2.SG.TermOp.OO ν Set.univ (X.Wu u) (X.Wu u') γ) = ∏ v, hsNormSq (haveI := FiniteDimensional.complete ℂ (X.Vloc u v); Formalism.L2.SG.RealObj.Jv (νl v) (X.Wloc u v) (X.Wloc u' v) (γ v)) := by
  intro D X u u' γ μl νl ν hH hQl hQ hinv
  let R : ∀ v, Subgroup (Formalism.REAL.UJ (X.B.I.ε v)) := fun v =>
    stG (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u)) (rv X.B.I v (X.zR u')) (γ v)
  have hRc : ∀ v, IsClosed (R v : Set (Formalism.REAL.UJ (X.B.I.ε v))) := fun v => stG_closed _ _ _ _ _
  have hr : ∀ v, ∀ s ∈ R v, (μl v).map (fun x => x * s) = μl v := fun v s hs =>
    GlobalTheory.T.unipotent_subgroup_UJ_haar_right_invariant (X.B.I.ε v) (2 * D.R.rS + 1) (R v) (hRc v) (fun g hg => GlobalTheory.T.realPlaceFlagUnipotentRadical_isUnipotent _ _ _ g hg.1) (μl v)
      (hH v) s hs
  have hq := quot_prod X.B.I.ε R μl νl ν hRc hH hr hQl hQ
  let ψ : ∀ v, Formalism.REAL.UJ (X.B.I.ε v) → (X.Vloc u' v →L[ℂ] X.Vloc u v) := fun v z =>
    Formalism.L2.SG.TermOp.rk1 (X.Wloc u v z) (X.Wloc u' v ((γ v)⁻¹ * z))
  let Φ : X.B.I.Ginf → (X.Vpi u' →L[ℂ] X.Vpi u) := fun x =>
    Formalism.L2.SG.TermOp.rk1 (X.Wu u x) (X.Wu u' (γ⁻¹ * x))
  have hψc : ∀ v, Continuous (ψ v) := fun v =>
    continuous_rankOneOperator (X.Wloc_cont u v) ((X.Wloc_cont u' v).comp (continuous_const.mul continuous_id))
  have hΦc : Continuous Φ :=
    continuous_rankOneOperator (X.Wu_spec u).2.2.1 ((X.Wu_spec u').2.2.1.comp (continuous_const.mul continuous_id))
  have hψi : ∀ v, ∀ s ∈ R v, ∀ x, ψ v (s * x) = ψ v x := fun v s hs x => hinv v s hs x
  have hΦr : ∀ x, ‖Φ x‖ = ∏ v, ‖ψ v (x v)‖ := by
    intro x
    simp only [Φ, ψ, norm_rankOneInnerOperator, X.Wu_tens, Formalism.L2.SG.RealObj.RankOneTensors.norm_tens (X.tensU u) (X.tensU_inner u),
      Formalism.L2.SG.RealObj.RankOneTensors.norm_tens (X.tensU u') (X.tensU_inner u'), ← Finset.prod_mul_distrib]
    rfl
  have hΦn : ∀ x, ‖Φ x‖ₑ = ∏ v, ‖ψ v (x v)‖ₑ := by
    intro x
    rw [← ofReal_norm, hΦr, ENNReal.ofReal_prod_of_nonneg fun v _ => norm_nonneg _]
    simp only [ofReal_norm]
  have hL : ∫⁻ x, ‖Φ x‖ₑ ∂ν = ∏ v, ∫⁻ z, ‖ψ v z‖ₑ ∂(νl v) := by
    simp_rw [hΦn]
    exact hq.1 (fun v z => ‖ψ v z‖ₑ) (fun v => (hψc v).measurable.enorm) fun v s hs x => by
      simp only [hψi v s hs x]
  have hOO : Formalism.L2.SG.TermOp.OO ν Set.univ (X.Wu u) (X.Wu u') γ = ∫ x, Φ x ∂ν := by
    unfold Formalism.L2.SG.TermOp.OO
    rw [Measure.restrict_univ]
  have hJv : ∀ v, Formalism.L2.SG.RealObj.Jv (νl v) (X.Wloc u v) (X.Wloc u' v) (γ v) = ∫ z, ψ v z ∂(νl v) := by
    intro v
    unfold Formalism.L2.SG.RealObj.Jv Formalism.L2.SG.TermOp.OO
    rw [Measure.restrict_univ]
  rw [hOO]
  simp only [hJv]
  by_cases h0 : ∃ v, ∫⁻ z, ‖ψ v z‖ₑ ∂(νl v) = 0
  · obtain ⟨v0, hv0⟩ := h0
    have hrhs : ∏ v, Formalism.MainNotions.S.hsNormSq (∫ z, ψ v z ∂(νl v)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ v0) ?_
      have hz : ψ v0 =ᵐ[νl v0] 0 := by
        have := (lintegral_eq_zero_iff (hψc v0).measurable.enorm).1 hv0
        filter_upwards [this] with z hz
        simpa using hz
      rw [integral_eq_zero_of_ae hz, hsNormSq_zero]
    have hlhs : ∫ x, Φ x ∂ν = 0 := by
      have hg : ∫⁻ x, ‖Φ x‖ₑ ∂ν = 0 := by
        rw [hL]; exact Finset.prod_eq_zero (Finset.mem_univ v0) hv0
      have hz : Φ =ᵐ[ν] 0 := by
        have := (lintegral_eq_zero_iff hΦc.measurable.enorm).1 hg
        filter_upwards [this] with z hz
        simpa using hz
      exact integral_eq_zero_of_ae hz
    rw [hrhs, hlhs, hsNormSq_zero]
  push_neg at h0
  by_cases hT : ∃ v, ∫⁻ z, ‖ψ v z‖ₑ ∂(νl v) = ⊤
  · obtain ⟨v0, hv0⟩ := hT
    have hrhs : ∏ v, Formalism.MainNotions.S.hsNormSq (∫ z, ψ v z ∂(νl v)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ v0) ?_
      have hni : ¬ Integrable (ψ v0) (νl v0) := fun hi => hi.2.ne hv0
      rw [integral_undef hni, hsNormSq_zero]
    have hg : ∫⁻ x, ‖Φ x‖ₑ ∂ν = ⊤ := by
      rw [hL, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v0), hv0]
      exact ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun v _ => h0 v)
    have hlhs : ∫ x, Φ x ∂ν = 0 := integral_undef fun hi => hi.2.ne hg
    rw [hrhs, hlhs, hsNormSq_zero]
  push_neg at hT
  have hψI : ∀ v, Integrable (ψ v) (νl v) := fun v =>
    ⟨(hψc v).aestronglyMeasurable, lt_top_iff_ne_top.2 (hT v)⟩
  have hΦI : Integrable Φ ν := ⟨hΦc.aestronglyMeasurable, by
    show ∫⁻ x, ‖Φ x‖ₑ ∂ν < ⊤
    rw [hL]; exact ENNReal.prod_lt_top fun v _ => lt_top_iff_ne_top.2 (hT v)⟩
  refine hs_tens X u u' _ _ fun y => ?_
  have hent : ∀ e : ∀ v, X.Vloc u v, ⟪X.tensU u e, (∫ x, Φ x ∂ν) (X.tensU u' y)⟫_ℂ =
      ⟪X.tensU u e, X.tensU u (fun v => (∫ z, ψ v z ∂(νl v)) (y v))⟫_ℂ := by
    intro e
    rw [X.tensU_inner]
    let L : (X.Vpi u' →L[ℂ] X.Vpi u) →L[ℂ] ℂ :=
      (innerSL ℂ (X.tensU u e)).comp (ContinuousLinearMap.apply ℂ (X.Vpi u) (X.tensU u' y))
    have h1 : L (∫ x, Φ x ∂ν) = ∫ x, L (Φ x) ∂ν := (L.integral_comp_comm hΦI).symm
    have h2 : ∀ v, ⟪e v, (∫ z, ψ v z ∂(νl v)) (y v)⟫_ℂ = ∫ z, ⟪e v, ψ v z (y v)⟫_ℂ ∂(νl v) := by
      intro v
      let Lv : (X.Vloc u' v →L[ℂ] X.Vloc u v) →L[ℂ] ℂ :=
        (innerSL ℂ (e v)).comp (ContinuousLinearMap.apply ℂ (X.Vloc u v) (y v))
      exact (Lv.integral_comp_comm (hψI v)).symm
    have h3 : ∀ x, L (Φ x) = ∏ v, ⟪e v, ψ v (x v) (y v)⟫_ℂ := by
      intro x
      show ⟪X.tensU u e, Φ x (X.tensU u' y)⟫_ℂ = _
      simp only [Φ, ψ, Formalism.L2.SG.TermOp.rankOneInnerOperator_apply, inner_smul_right, X.Wu_tens, X.tensU_inner,
        ← Finset.prod_mul_distrib]
      rfl
    have h4 := hq.2 (fun v z => ⟪e v, ψ v z (y v)⟫_ℂ)
      (fun v => (continuous_const.inner ((hψc v).clm_apply continuous_const)).measurable)
      (fun v s hs x => by simp only [hψi v s hs x])
    show L (∫ x, Φ x ∂ν) = _
    rw [h1, integral_congr_ae (Filter.Eventually.of_forall h3), h4]
    exact Finset.prod_congr rfl fun v _ => (h2 v).symm
  set d := (∫ x, Φ x ∂ν) (X.tensU u' y) - X.tensU u (fun v => (∫ z, ψ v z ∂(νl v)) (y v)) with hd
  have hw : ∀ w ∈ Submodule.span ℂ (Set.range (X.tensU u)), ⟪w, d⟫_ℂ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨e, rfl⟩ := hw
      rw [hd, inner_sub_right, hent, sub_self]
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  have := hw d (by rw [X.tensU_span u]; exact Submodule.mem_top)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
