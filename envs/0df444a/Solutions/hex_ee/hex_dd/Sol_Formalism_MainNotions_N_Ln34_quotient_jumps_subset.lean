-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.quotient_jumps_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:27:32.176741+00:00
-- url     : https://prove2.me/submissions/a6421ae0-109b-4e9b-b658-060899324cef

import Definitions.hex_c4.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MixedPositionHypothesis
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_f4.hex_46.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_QuotPf
import Theorems.hex_5e.hex_c0.Thm_Formalism_MainNotions_N_Ln34_qpf_isJumpV_iff_pos
import Theorems.hex_a9.hex_fb.Thm_Formalism_MainNotions_N_Ln34_qpf_multV_nonneg
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_e9.Thm_Formalism_MainNotions_LiftingTheory_lkd_local
import Theorems.hex_02.hex_af.Thm_Formalism_ResultantValuation_ParabolicCounting_smul_def
import Theorems.hex_66.hex_b9.Thm_Formalism_WachCohomologyFacts_LaurentOrder_algebraMap_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (D : D7) (h8 : adm8 D) (h11 : adm11 D) : quotR D := by
  unfold quotR
  intro l _ hl2 K LL hG
  unfold quotA
  intro T₁ T₂ F hc1 hc2 hon τ X hJ a ha
  haveI : IsLocalRing ↥(OL LL) := Formalism.MainNotions.LiftingTheory.lkd_local (D.loc l) LL
  have hden : Formalism.MainNotions.LiftingTheory.lker_Den ↥LL.1 ↥(OL LL) := by
    intro c
    have hint : IsIntegral ℚ_[l] c := Algebra.IsIntegral.isIntegral c
    have halg : IsAlgebraic ℤ_[l] c := (IsFractionRing.isAlgebraic_iff ℤ_[l] ℚ_[l] ↥LL.1).2 hint.isAlgebraic
    have hinj : Function.Injective (algebraMap ℤ_[l] ↥LL.1) := by
      rw [IsScalarTower.algebraMap_eq ℤ_[l] ℚ_[l] ↥LL.1]
      exact (algebraMap ℚ_[l] ↥LL.1).injective.comp (IsFractionRing.injective ℤ_[l] ℚ_[l])
    obtain ⟨y, hy, hyc⟩ : ∃ y ≠ (0 : ℤ_[l]), IsIntegral ℤ_[l] (y • c) := by
      exact IsAlgebraic.exists_integral_multiple halg
    refine ⟨algebraMap ℤ_[l] ↥(OL LL) y, ?_, ⟨y • c, hyc⟩, ?_⟩
    · rw [← IsScalarTower.algebraMap_apply]
      exact fun h => hy (hinj (h.trans (map_zero _).symm))
    · rw [← IsScalarTower.algebraMap_apply]
      change _ = y • c
      rw [Algebra.smul_def]
  have hses : IsSESLat (Qp := ℚ_[l]) (Formalism.MainNotions.LiftingTheory.lker_ι F hon hden) F := by
    refine ⟨(LinearMap.ker F.f).injective_subtype, Formalism.MainNotions.LiftingTheory.lker_surj F hon, hon,
      fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, ?_⟩, fun y hy => hy⟩
    rintro ⟨y, rfl⟩
    exact LinearMap.mem_ker.1 y.2
  obtain ⟨-, -, hmult⟩ := h11 l K LL _ T₁ T₂ (Formalism.MainNotions.LiftingTheory.lker_ι F hon hden) F hses hc1
  apply hJ
  rw [qpf_isJumpV_iff_pos _ _ τ ((h8 l K LL T₂).2 τ).1] at ha
  rw [qpf_isJumpV_iff_pos _ _ τ ((h8 l K LL T₁).2 τ).1, hmult τ a]
  have h0 := qpf_multV_nonneg _ _ τ ((h8 l K LL (Formalism.MainNotions.LiftingTheory.lker_T₀ F hon hden)).2 τ).1 a
  omega
end Formalism.MainNotions.N.Ln34
