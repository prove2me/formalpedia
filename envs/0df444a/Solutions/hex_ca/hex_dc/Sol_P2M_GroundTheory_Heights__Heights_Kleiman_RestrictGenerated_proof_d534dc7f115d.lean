-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_RestrictGenerated_proof_d534dc7f115d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:54:48.163062+00:00
-- url     : https://prove2.me/submissions/5a6bb74e-2f3e-46da-b6d7-358f385f0f6a

import Mathlib
import Definitions.hex_d5.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsRestrictGenerated
import Definitions.hex_26.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepThreeOnWGen
import Definitions.hex_d0.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PRestrictGenerated
import Theorems.hex_aa.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_RestrictGenerated_liftChart_toChartY_df4fa082de3e
import Theorems.hex_ec.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_RestrictGenerated_r_zero_1acae039ee44
import Theorems.hex_2e.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_RestrictGenerated_r_sub_c165d8124f4e
import Theorems.hex_12.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_RestrictGenerated_exists_of_mem_430a486d49f9
import Theorems.hex_7a.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_RestrictGenerated_mem_twist_of_eq_zero_e2a97b30400f
import Theorems.hex_14.hex_75.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_OnW_Gen_sub_le_twist_idealSys_of_mem_3c789ee31b60
import Theorems.hex_99.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_primeOf_of_isHomogeneous_ce26327b239d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open RestrictGenerated
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace RestrictGenerated
theorem _root_.solution : RestrictGenerated.Statement.{u, w} := by
  intro S _ Ω _ _ N x K' _ _ y hxy pp _ hyp Q Q' r h hgen I
  have hX : ∀ i, (X i : Poly S N) ∈ pp ↔ y i = 0 := fun i => by
    rw [← hyp, mem_primeOf_of_isHomogeneous y (isHomogeneous_X S i), aeval_X]
  have hQtw : ∀ (I' : Chart x) (i : Fin (N + 1)), i ∈ I'.1 → y i = 0 →
      Q.toSubSystem.sub I' ≤ (Q.toSubSystem.twist (idealSys x pp)).sub I' := fun I' i hi hyi =>
    StepThree.OnW.Gen.sub_le_twist_idealSys_of_mem _ I' hi ((hX i).mpr hyi)
  by_cases hI : ∀ i ∈ I.1, y i ≠ 0
  swap
  · push Not at hI
    obtain ⟨i, hi, hyi⟩ := hI
    exact le_sup_of_le_right (hQtw I i hi hyi)

  have hlift : ∀ t ∈ Q'.toSubSystem.secs, ∃ s : Chart x → Ω, (∀ I', s I' ∈ Q.toSubSystem.sub I') ∧
      (∀ I₁ I₂ : Chart x, I₁.1 ⊆ I₂.1 →
        s I₁ - s I₂ ∈ (Q.toSubSystem.twist (idealSys x pp)).sub I₂) ∧
      ∀ (I' : Chart x) (hI' : ∀ i ∈ I'.1, y i ≠ 0), r (s I') = t := by
    intro t ht
    have ht' : ∀ J, t ∈ Q'.toSubSystem.sub J := fun J => (Submodule.mem_iInf _).mp ht J
    choose w hw hrw using fun J => exists_of_mem h J (ht' J)
    classical
    have hmem : ∀ I', (if hI' : ∀ i ∈ I'.1, y i ≠ 0 then w (toChartY y I' hI') else 0) ∈
        Q.toSubSystem.sub I' := by
      intro I'
      split_ifs with hI'
      · have := hw (toChartY y I' hI')
        rwa [liftChart_toChartY] at this
      · exact zero_mem _
    refine ⟨fun I' => if hI' : ∀ i ∈ I'.1, y i ≠ 0 then w (toChartY y I' hI') else 0, hmem,
      fun I₁ I₂ h12 => ?_, fun I' hI' => ?_⟩
    · by_cases h2 : ∀ i ∈ I₂.1, y i ≠ 0
      · have h1 : ∀ i ∈ I₁.1, y i ≠ 0 := fun i hi => h2 i (h12 hi)
        have hm1 := Q.toSubSystem.mono I₁ I₂ h12 _ (hw (toChartY y I₁ h1))
        have hm2 := hw (toChartY y I₂ h2)
        dsimp only
        rw [dif_pos h1, dif_pos h2]
        exact mem_twist_of_eq_zero Q Q' hyp h (toChartY y I₂ h2) (sub_mem hm1 hm2)
          (by rw [r_sub h (toChartY y I₂ h2) hm1 hm2, hrw, hrw, sub_self])
      · push Not at h2
        obtain ⟨i, hi, hyi⟩ := h2
        exact hQtw I₂ i hi hyi (sub_mem (Q.toSubSystem.mono I₁ I₂ h12 _ (hmem I₁)) (hmem I₂))
    · dsimp only
      rw [dif_pos hI']
      exact hrw _
  let J : Chart y := toChartY y I hI
  have hJ : ∀ t ∈ Q'.toSubSystem.sub J, ∃ u ∈ Submodule.span (chartRing S x I)
      {z | ∃ s : Chart x → Ω, (∀ I', s I' ∈ Q.toSubSystem.sub I') ∧
        (∀ I₁ I₂ : Chart x, I₁.1 ⊆ I₂.1 → s I₁ - s I₂ ∈ (Q.toSubSystem.twist (idealSys x pp)).sub I₂) ∧
        z = s I}, u ∈ Q.toSubSystem.sub I ∧ r u = t := by
    intro t ht
    rw [← hgen J] at ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨s, hs, hc, hr⟩ := hlift t ht
      exact ⟨s I, Submodule.subset_span ⟨s, hs, hc, rfl⟩, hs I, hr I hI⟩
    | zero => exact ⟨0, zero_mem _, zero_mem _, r_zero h J⟩
    | add t t' _ _ ht ht' =>
      obtain ⟨u, hu, hu', rfl⟩ := ht
      obtain ⟨v, hv, hv', rfl⟩ := ht'
      exact ⟨u + v, add_mem hu hv, add_mem hu' hv', h.add J u hu' v hv'⟩
    | smul b t _ ht =>
      obtain ⟨u, hu, hu', rfl⟩ := ht
      obtain ⟨f, s, e, hs, hf, hse, hb⟩ := b.2
      let a : chartRing S x I := ⟨aeval x f / aeval x s, f, s, e, hs, hf, hse, rfl⟩
      refine ⟨a • u, Submodule.smul_mem _ a hu, Submodule.smul_mem _ a hu', ?_⟩
      show r (aeval x f / aeval x s * u) = (b : K') * r u
      rw [h.smul J u hu' f s e hs hf hse, hb]
  intro q hq
  obtain ⟨u, hu, hu', hru⟩ := hJ (r q) (h.mem J q hq)
  have hd : q - u ∈ (Q.toSubSystem.twist (idealSys x pp)).sub I :=
    mem_twist_of_eq_zero Q Q' hyp h J (sub_mem hq hu') (by rw [r_sub h J hq hu', hru, sub_self])
  rw [show q = u + (q - u) by abel]
  exact Submodule.add_mem_sup hu hd
end RestrictGenerated
end GroundTheory.Heights₂.Heights.Kleiman
