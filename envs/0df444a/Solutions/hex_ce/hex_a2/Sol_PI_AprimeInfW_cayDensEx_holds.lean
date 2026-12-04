-- Prove2me | solution 1 for PI.AprimeInfW.cayDensEx_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:48:51.988415+00:00
-- url     : https://prove2.me/submissions/8a657dfe-7c3d-41e1-b074-1f2359dcf297

import Mathlib
import Definitions.hex_8b.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SumLPresHolds
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_8c.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensExHaar
import Definitions.hex_99.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensEx
import Theorems.hex_e3.hex_98.Thm_PI_AprimeInfW_CDX_rel_iff
import Theorems.hex_8f.hex_5a.Thm_PI_AprimeInfW_CDX_isUnit_of_mem_cayley_domain
import Theorems.hex_f2.hex_91.Thm_PI_AprimeInfW_CDX_cayR_eq
import Theorems.hex_a4.hex_2e.Thm_PI_AprimeInfW_CDX_cay_mat
import Theorems.hex_2a.hex_62.Thm_HcHDC_cayDensU
import Theorems.hex_02.hex_1c.Thm_HcInf_cayF_spec
import Theorems.hex_57.hex_0e.Thm_HcInf_cayley_inverse_iff
import Theorems.hex_93.hex_fc.Thm_HcInf_cayley_inverse_measurable
import Theorems.hex_6a.hex_99.Thm_HcInf_isOpen_cell_domain
import Theorems.hex_19.hex_38.Thm_HcInf_zero_mem_cayley_domain
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Metric Matrix Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped ENNReal
open CDX
namespace PI.AprimeInfW
theorem _root_.solution : CayDensEx := by
  intro n ε
  classical
  set φ := phiC ε with hφ
  set ψ := psiC ε with hψ
  set φM := φ.toHomeomorph.toMeasurableEquiv with hφM
  set ψM := ψ.toHomeomorph.toMeasurableEquiv with hψM
  set m : Measure (HcS.BasicNotions.UpqT (pP ε) (pQ ε)) := (Formalism.REAL.muG ε).map φM with hm
  haveI : m.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map (Formalism.REAL.muG ε) φ
  set lam : Measure (HcS.BasicNotions.lieU (pP ε) (pQ ε)) := (volume : Measure (gLie ε)).map ψM with hlam
  haveI : lam.IsAddHaarMeasure := ψ.isAddHaarMeasure_map volume
  obtain ⟨D, hD, hDm, f, hfm, hfc, -, hfT, hmap⟩ := HcHDC.cayDensU (pP ε) (pQ ε) m lam
  have hψ0 : ψ 0 = 0 := map_zero ψ
  have hψc : ContinuousAt ψ 0 := ψ.continuous.continuousAt
  have hN1 : ψ ⁻¹' D ∈ 𝓝 (0 : gLie ε) := hψc.preimage_mem_nhds (by rw [hψ0]; exact hD)
  have hN2 : ψ ⁻¹' HcInf.D0 (pP ε) (pQ ε) ∈ 𝓝 (0 : gLie ε) :=
    hψc.preimage_mem_nhds (by rw [hψ0]; exact HcInf.isOpen_cell_domain.mem_nhds HcInf.zero_mem_cayley_domain)
  have hN3 : ψ ⁻¹' {X | f X ≠ ⊤} ∈ 𝓝 (0 : gLie ε) :=
    hψc.preimage_mem_nhds (by rw [hψ0]; exact hfc.eventually_ne hfT)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem hN1 hN2) hN3)
  refine ⟨r₀, hr₀, fun x => (f (ψ x)).toReal, ?_, ?_, ?_⟩
  · exact ENNReal.measurable_toReal.comp (hfm.comp ψ.continuous.measurable)
  · have h1 : ContinuousAt (fun x => f (ψ x)) 0 :=
      ContinuousAt.comp (x := 0) (by rw [hψ0]; exact hfc) hψc
    have h2 : ContinuousAt ENNReal.toReal (f (ψ 0)) := ENNReal.continuousAt_toReal (by rw [hψ0]; exact hfT)
    exact ContinuousAt.comp (f := fun x => f (ψ x)) (x := 0) h2 h1
  · intro S hS hSm
    have hpt : ∀ x ∈ S, ψ x ∈ D ∧ ψ x ∈ HcInf.D0 (pP ε) (pQ ε) ∧ f (ψ x) ≠ ⊤ := fun x hx =>
      ⟨(hball (hS hx)).1.1, (hball (hS hx)).1.2, (hball (hS hx)).2⟩
    set T := ψM '' S with hTdef
    have hT : MeasurableSet T := ψM.measurableSet_image.2 hSm
    have hTD : T ⊆ D := by rintro _ ⟨x, hx, rfl⟩; exact (hpt x hx).1

    have hset : φM ⁻¹' HcInf.cayS T =
        (fun x : gLie ε => cayR ε (x : EuclideanSpace ℝ (Fin n × Fin n × Bool))) '' S := by
      ext g
      constructor
      · rintro ⟨X, ⟨x, hx, rfl⟩, hgX⟩
        refine ⟨x, hx, ?_⟩
        have hu := isUnit_of_mem_cayley_domain ε x (hpt x hx).2.1
        exact cayR_eq ε _ g (cay_mat _ _ hu ((rel_iff ε g x).1 hgX))
      · rintro ⟨x, hx, rfl⟩
        have hD0 := (hpt x hx).2.1
        have hu := isUnit_of_mem_cayley_domain ε x hD0
        set h := HcInf.cayF (pP ε) (pQ ε) (ψ x) with hh
        have hs := HcInf.cayF_spec (ψ x) hD0
        have hrel := (rel_iff ε (φ.symm h) x).1 (by rw [ContinuousMulEquiv.apply_symm_apply]; exact hs)
        have hc : cayR ε (x : EuclideanSpace ℝ (Fin n × Fin n × Bool)) = φ.symm h :=
          cayR_eq ε _ _ (cay_mat _ _ hu hrel)
        refine ⟨ψ x, ⟨x, hx, rfl⟩, ?_⟩
        show HcS.BasicNotions.UpqT.mat (φ (cayR ε (x : EuclideanSpace ℝ (Fin n × Fin n × Bool)))) * _ = _
        rw [hc, ContinuousMulEquiv.apply_symm_apply]
        exact hs
    have hsetD : HcInf.cayInv (pP ε) (pQ ε) ⁻¹' T ∩ HcInf.cayS D = HcInf.cayS T := by
      ext g
      constructor
      · rintro ⟨hgT, X, hXD, hgX⟩
        have e := HcInf.cayley_inverse_iff _ _ g X hgX
        exact ⟨X, e ▸ hgT, hgX⟩
      · rintro ⟨X, hXT, hgX⟩
        have e := HcInf.cayley_inverse_iff _ _ g X hgX
        exact ⟨show HcInf.cayInv _ _ g ∈ T from e ▸ hXT, X, hTD hXT, hgX⟩
    have hmeasT := HcInf.cayley_inverse_measurable (pP ε) (pQ ε) hT
    calc Formalism.REAL.muG ε ((fun x : gLie ε => cayR ε (x : EuclideanSpace ℝ (Fin n × Fin n × Bool))) '' S)
        = m (HcInf.cayS T) := by rw [hm, MeasurableEquiv.map_apply, hset]
      _ = ((m.restrict (HcInf.cayS D)).map (HcInf.cayInv (pP ε) (pQ ε))) T := by
          rw [Measure.map_apply (HcInf.cayley_inverse_measurable _ _) hT, Measure.restrict_apply hmeasT, hsetD]
      _ = ∫⁻ X in T, f X ∂lam := by
          rw [hmap, withDensity_apply _ hT, Measure.restrict_restrict hT, Set.inter_eq_left.2 hTD]
      _ = ∫⁻ x in S, f (ψ x) := by
          rw [hlam, MeasurableEquiv.restrict_map, hTdef, MeasurableEquiv.preimage_image, lintegral_map_equiv]
          rfl
      _ = ∫⁻ x in S, ENNReal.ofReal ((f (ψ x)).toReal) := by
          refine setLIntegral_congr_fun hSm (fun x hx => ?_)
          exact (ENNReal.ofReal_toReal (hpt x hx).2.2).symm
end PI.AprimeInfW
