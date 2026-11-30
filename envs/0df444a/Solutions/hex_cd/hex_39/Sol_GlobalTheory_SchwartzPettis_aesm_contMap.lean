-- Prove2me | solution 1 for GlobalTheory.SchwartzPettis.aesm_contMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:39:10.776721+00:00
-- url     : https://prove2.me/submissions/5e89d095-578c-4f87-b837-8f2872511769

import Mathlib
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
import Theorems.hex_3a.hex_b1.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerA
import Theorems.hex_22.hex_23.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerB
import Theorems.hex_65.hex_ad.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_ell
import Theorems.hex_7d.hex_f7.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromCols
import Theorems.hex_e6.hex_6f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromRows
import Theorems.hex_d1.hex_25.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_lowW
import Theorems.hex_6a.hex_5f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_strictUpper
import Theorems.hex_02.hex_17.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_subS
import Theorems.hex_23.hex_8e.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_supS
import Theorems.hex_67.hex_3f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_upper
import Theorems.hex_56.hex_67.Thm_Formalism_FourierDecayAlt_P_Ux10_continuous_psi_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerA
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerB
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_ell
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromCols
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromRows
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_lowW
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_strictUpper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_subS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_supS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_upper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.continuous_psi_comp



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchwartzPettis
namespace GlobalTheory.SchwartzPettis
theorem _root_.solution {T K W : Type} [MeasurableSpace T] {μ : Measure T} [TopologicalSpace K] [CompactSpace K]
    [SecondCountableTopology K] [T2Space K] [NormedAddCommGroup W] [SecondCountableTopology W]
    (h : T → C(K, W)) (hm : ∀ x, AEStronglyMeasurable (fun t => h t x) μ) : AEStronglyMeasurable h μ := by
  borelize C(K, W)
  have hb : ∀ (b : C(K, W)) (r : ℝ), 0 ≤ r → NullMeasurableSet (h ⁻¹' Metric.closedBall b r) μ := by
    intro b r hr
    obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense K
    have e : h ⁻¹' Metric.closedBall b r = ⋂ x ∈ D, (fun t => ‖h t x - b x‖) ⁻¹' Iic r := by
      ext t
      rw [mem_preimage, Metric.mem_closedBall, ContinuousMap.dist_le hr]
      simp only [mem_preimage, mem_iInter, mem_Iic, dist_eq_norm]
      refine ⟨fun H x _ => H x, fun H x => ?_⟩
      exact (isClosed_le (f := fun x => ‖h t x - b x‖) (by fun_prop) continuous_const).closure_subset_iff.2
        (fun x hx => H x hx) (hD x)
    rw [e]
    exact NullMeasurableSet.biInter hDc fun x _ =>
      ((hm x).sub aestronglyMeasurable_const).norm.aemeasurable.nullMeasurable measurableSet_Iic
  have hN : NullMeasurable h μ := by
    refine (@measurable_of_isOpen _ (NullMeasurableSpace T μ) _ _ _ _ h fun U hU => ?_ :)
    show NullMeasurableSet (h ⁻¹' U) μ
    have h1 : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ U := fun x hx =>
      Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
    choose! r hr hrU using h1
    obtain ⟨S, hSU, hSc, hS⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := U)
      (f := fun x => Metric.closedBall x (r x)) fun x hx => mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x (hr x hx))
    have e : U = ⋃ x ∈ S, Metric.closedBall x (r x) :=
      hS.antisymm (iUnion₂_subset fun x hx => hrU x (hSU hx))
    rw [e, preimage_iUnion₂]
    exact NullMeasurableSet.biUnion hSc fun x hx => hb x _ (hr x (hSU hx)).le
  exact hN.aemeasurable.aestronglyMeasurable
end GlobalTheory.SchwartzPettis
