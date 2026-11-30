-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.Gram.gramSlice_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:48:47.863132+00:00
-- url     : https://prove2.me/submissions/2158eca5-2c7c-4279-9494-dca2dd3372c8

import Definitions.hex_b7.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFdGramCut
import Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_UnipotentHaarConjInvariant
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_9b.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GfEqOfZhat
import Theorems.hex_6b.hex_bc.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_rel_of
import Theorems.hex_d3.hex_05.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_rel_trans
import Theorems.hex_e6.hex_8a.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_gf_eq_of_zhat
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_2f.hex_27.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_unipotent_normal_unitary
import Theorems.hex_a5.hex_78.Thm_PI_UnitaryGroupMassFormula_DLm_unipotent_integral_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm PI.UnitaryGroupMassFormula.DLm.Gram
open Classical
namespace PI.UnitaryGroupMassFormula.DLm.Gram
theorem _root_.solution (hW : GsWitt) (hF : GsFrames) : GramSlice := by
  intro k r z z' hk hr hz hz'
  obtain ⟨Fr, hne, hU, hinv, heq, hrel, hloc⟩ := hF k r z z' hk hr hz hz'
  let T : B.Mat k r → B.Mat k r × B.Mat k r := fun g => if h : (Fr g).Nonempty then h.some else (1, 1)
  have hT : ∀ g ∈ B.GV k r, 0 < Gf k r z z' g → T g ∈ Fr g := by
    intro g hg hG
    have h := hne g hg hG
    simp only [T, dif_pos h]
    exact h.some_mem
  have Wz := Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z
  have Wz' := Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z'
  have Gz := PI.UnitaryGroupMassFormula.DLm.unipotent_integral_closed k r z hz
  have Gz' := PI.UnitaryGroupMassFormula.DLm.unipotent_integral_closed k r z' hz'
  refine ⟨T, fun g hg hG => hU g hg hG _ (hT g hg hG), ?_, ?_, ?_⟩
  · intro g hg hG n hn n' hn'
    simp only [T, hinv g hg hG n hn n' hn']
  · intro g₁ hg₁ g₂ hg₂ hG₁ hZ
    have hG₂ : 0 < Gf k r z z' g₂ := by rw [gf_eq_of_zhat hZ]; exact hG₁
    obtain ⟨c, hc, n, hn, n', hn', c', hc', e⟩ := hW k r z z' hk hr hz hz' g₁ hg₁ g₂ hg₂ hG₁ hZ
    set p := T g₁ with hp
    have hp1 : p ∈ Fr g₁ := hT g₁ hg₁ hG₁
    obtain ⟨hpa, hpb⟩ := hU g₁ hg₁ hG₁ p hp1
    have hp2 : (p.1 * c⁻¹, c'⁻¹ * p.2) ∈ Fr g₂ := by
      rw [e]; exact heq g₁ hg₁ hG₁ c hc n hn n' hn' c' hc' p hp1
    have hr1 : Rel z z' (nrm T g₁) (p.1 * c⁻¹ * g₂ * (c'⁻¹ * p.2)) := by
      have hua := Wz.unit p.1 hpa
      have hub := Wz'.unit p.2 hpb
      have hcu := Wz.unit c hc
      have hcu' := Wz'.unit c' hc'
      have hx : p.1 * n⁻¹ * p.1⁻¹ ∈ C2.N0set k r z := unipotent_normal_unitary hz hpa (Gz.inv_mem n hn)
      have hy : p.2⁻¹ * n' * p.2 ∈ C2.N0set k r z' := by
        have := unipotent_normal_unitary hz' (Wz'.inv_mem p.2 hpb) hn'
        rwa [Matrix.nonsing_inv_nonsing_inv p.2 hub] at this
      refine rel_of hz hz' hx hy ?_
      show p.1 * c⁻¹ * g₂ * (c'⁻¹ * p.2) = p.1 * n⁻¹ * p.1⁻¹ * (p.1 * g₁ * p.2) * (p.2⁻¹ * n' * p.2)
      rw [e]
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hcu, Matrix.nonsing_inv_mul_cancel_left _ _ hua,
        Matrix.mul_nonsing_inv_cancel_left _ _ hcu', Matrix.mul_nonsing_inv_cancel_left _ _ hub]
    have hr2 : Rel z z' (p.1 * c⁻¹ * g₂ * (c'⁻¹ * p.2)) (nrm T g₂) :=
      hrel g₂ hg₂ hG₂ _ hp2 _ (hT g₂ hg₂ hG₂)
    exact rel_trans hz hz' hr1 hr2
  · intro g₀ hg₀ hG₀
    obtain ⟨O, Fl, hO, hgO, hs, hFl⟩ := hloc g₀ hg₀ hG₀
    refine ⟨O, Fl, hO, hgO, hs, fun g hgO' hg hG => ?_⟩
    have h1 := hFl g hgO' hg hG
    obtain ⟨ha, hb⟩ := hU g hg hG _ h1
    exact ⟨ha, hb, hrel g hg hG _ h1 _ (hT g hg hG)⟩
end PI.UnitaryGroupMassFormula.DLm.Gram
