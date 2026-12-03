-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_UnitaryMinkowskiBound_proof_7a719feed88e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T21:38:07.438205+00:00
-- url     : https://prove2.me/submissions/ea6ca9cd-6ac5-42c6-bceb-324b53991332

import Mathlib
import Definitions.hex_e0.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsFurther
import Definitions.hex_a7.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PowLeSqrtDetGram
import Definitions.hex_85.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_LinearIndependentReal
import Definitions.hex_7c.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PFirstMinPos
import Definitions.hex_91.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_HodgeFrameInjective
import Theorems.hex_ee.hex_30.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_inner_hodgeFrame_67bf2d914968
import Theorems.hex_5e.hex_28.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeFrame_injective_38cded099f90
import Theorems.hex_07.hex_08.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_firstMinimum_le_period_norm_8b2c00d3639d
import Theorems.hex_27.hex_54.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeInner_self_811622f53bee
import Theorems.hex_b0.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_exists_isZBasis_d5773f34e597
import Theorems.hex_d7.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_finrank_eq_40cf84cefc3a
import Theorems.hex_fa.hex_21.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_linearIndependent_real_a9dd0ea745b8
import Theorems.hex_4a.hex_31.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_card_eq_of_isZBasis_32d29f2412b9
import Theorems.hex_7c.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_pow_le_sqrt_det_gram_a54bc1b65f7d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace UnitaryMinkowskiBound
theorem _root_.solution : UnitaryMinkowskiBound.Statement := by
  intro II Ψ _ K _ ι _ Ω _ _ E _ _ Em _ _ _ D z hz I hI ρ v hv
  classical
  have hex := D.herm.exists_isZBasis hI
  have hcov : D.covolZ z I = Real.sqrt (Matrix.of fun k l =>
      D.hodgeInner z (hex.choose_spec.choose k) (hex.choose_spec.choose l)).det := by
    unfold FullerData.covolZ
    rw [dif_pos hex]
  have hb : IsZBasis I hex.choose_spec.choose := hex.choose_spec.choose_spec
  have hm : hex.choose = 2 * D.f * ρ := by
    rw [card_eq_of_isZBasis hv hb, D.herm.finrank_eq]
    rfl
  set b := hex.choose_spec.choose
  let u : Fin hex.choose → EuclideanSpace ℂ (Ψ × Fin D.N) := fun k => D.hodgeFrame z (D.embHom (b k))
  have hbQ : LinearIndependent ℚ b := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hb.1
  have hu_li : LinearIndependent ℝ u :=
    (D.herm.linearIndependent_real hbQ).map' (D.hodgeFrame z)
      (LinearMap.ker_eq_bot.2 (D.hodgeFrame_injective hz))
  have hgram : Matrix.gram ℝ u = Matrix.of fun k l => D.hodgeInner z (b k) (b l) := by
    ext k l
    exact D.inner_hodgeFrame z _ _
  have hlam0 : 0 ≤ D.lam1 z :=
    Real.sInf_nonneg (by rintro x ⟨w, -, -, rfl⟩; exact Real.sqrt_nonneg _)
  have hmin : ∀ x ∈ Submodule.span ℤ (Set.range u), x ≠ 0 → D.lam1 z ≤ ‖x‖ := by
    intro x hx hx0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
    have hw : ∑ k, c k • u k = D.hodgeFrame z (D.embHom (∑ k, c k • b k)) := by
      simp only [u, map_sum, map_zsmul]
    have hwI : ∑ k, c k • b k ∈ I := (hb.2 _).2 ((Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨c, rfl⟩)
    have hw0 : ∑ k, c k • b k ≠ 0 := by
      intro h
      apply hx0
      rw [hw, h, map_zero, map_zero]
    rw [hw, norm_eq_sqrt_real_inner, D.inner_hodgeFrame, D.hodgeInner_self]
    exact D.firstMinimum_le_period_norm z (hI hwI) hw0
  have key := pow_le_sqrt_det_gram u hu_li hlam0 hmin
  rw [hgram, ← hcov, hm] at key
  push_cast at key
  exact key
end UnitaryMinkowskiBound
end GroundTheory.Heights₂.Heights.NineStatements
