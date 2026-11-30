-- Prove2me | solution 1 for GlobalTheory.Cyc.TwistKill.pow_kills_cyclotomic_H1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:59:52.141667+00:00
-- url     : https://prove2.me/submissions/7d9a00d5-ebcf-4c65-8dcc-c46e713b930a

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_fc.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicNormZpowSubOnePadicValIntStatement
import Definitions.hex_5b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorPropertiesStatement
import Definitions.hex_40.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDecompositionCompletedCyclotomicIntegersStatement
import Definitions.hex_59.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerGeneratorMatrixPerturbationStatement
import Definitions.hex_6e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTateMaximalIdealKillsFirstCohomologyStatement
import Definitions.hex_e2.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerFixedIffMemCompletedIntegersStatement
import Definitions.hex_c3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTwistCocycleCoboundary
import Theorems.hex_33.hex_80.Thm_GlobalTheory_Cyc_TwistKill_hinf_le_gj
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_Cyc_TwistKill_norm_l_lt
import Theorems.hex_be.hex_51.Thm_GlobalTheory_Cyc_TwistKill_vanish
import Theorems.hex_e0.hex_fa.Thm_GlobalTheory_Cyc_TwistKill_chiC_hinf
import Theorems.hex_92.hex_ad.Thm_GlobalTheory_Cyc_TwistKill_conj_hinf
import Theorems.hex_8f.hex_a1.Thm_GlobalTheory_Cyc_TwistKill_modify
import Theorems.hex_8d.hex_07.Thm_GlobalTheory_Cyc_TwistKill_solve
import Theorems.hex_d1.hex_bd.Thm_GlobalTheory_Cyc_TateS_solve
import Theorems.hex_c5.hex_a6.Thm_GlobalTheory_T_cyclotomicTower_fixed_iff_mem_completedIntegers
import Theorems.hex_75.hex_bc.Thm_GlobalTheory_T_cyclotomic_tate_maximalIdeal_kills_first_cohomology
import Theorems.hex_0f.hex_fa.Thm_GlobalTheory_T_exists_cyclotomicTowerLevelGenerator_properties
import Theorems.hex_a2.hex_44.Thm_GlobalTheory_TateDecomp_norm_l_lt
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TwistKill
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.TwistKill
theorem _root_.solution (l : ℕ) [Fact l.Prime] (act : GQ l →* (PadicComplex l ≃+* PadicComplex l))
    (χ : GQ l →* ℚ_[l]ˣ) (ha : IsActC act) (hχ : IsCyc χ) (K : FinExt l) (s : ℕ) (hs : Lev l s)
    (j : ℤ) (hj : j ≠ 0) (c : GQ l → PadicComplex l)
    (hc : CocOn (Gj K s) (fun g y => chiC χ j g * act g y) {y | ‖y‖ ≤ 1} c) :
    CobOn (Gj K s) (fun g y => chiC χ j g * act g y) {y | ‖y‖ ≤ 1}
      (fun g => (l : PadicComplex l) ^ (1 + s + padicValInt l j) * c g) := by
  have hle := hinf_le_gj K s
  obtain ⟨x, hx, hx2⟩ := GlobalTheory.T.cyclotomic_tate_maximalIdeal_kills_first_cohomology l act ha K 1 (l : PadicComplex l)
    ⟨l, natCast_mem (Kinf K) l, by simp⟩ norm_l_lt (fun g _ => c g)
    ⟨continuousOn_pi.2 fun _ => hc.1.mono hle, fun g hg _ => hc.2.1 g (hle hg),
      fun g hg h hh => by
        funext k
        have := hc.2.2 g (hle hg) h (hle hh)
        simpa [chiC_hinf hχ K j hg] using this⟩
  have hx3 : ∀ h ∈ Hinf K, (l : PadicComplex l) * c h = act h (x 0) - x 0 := fun h hh => by
    simpa using congrFun (hx2 h hh) 0
  have hc1 := modify ha hχ (Gj K s) j 1 c hc (x 0) (hx 0)
  set c1 : GQ l → PadicComplex l :=
    fun g => (l : PadicComplex l) ^ 1 * c g - (chiC χ j g * act g (x 0) - x 0) with hc1def
  have hc1H : ∀ h ∈ Hinf K, c1 h = 0 := fun h hh => by
    simp only [hc1def, pow_one, hx3 h hh, chiC_hinf hχ K j hh, one_mul, sub_self]
  obtain ⟨⟨γ, hγ⟩, hgen⟩ := GlobalTheory.T.exists_cyclotomicTowerLevelGenerator_properties l act χ ha hχ K s hs
  have hO : c1 γ ∈ Ohat K := by
    refine (GlobalTheory.T.cyclotomicTower_fixed_iff_mem_completedIntegers l act ha K _ (hc1.2.1 γ hγ.1)).1 fun h hh => ?_
    have hconj := conj_hinf hχ K s hγ.1 hh
    have e1 := hc1.2.2 h (hle hh) γ hγ.1
    have e2 := hc1.2.2 γ hγ.1 _ (hle hconj)
    have e3 : γ * (γ⁻¹ * h * γ) = h * γ := by group
    rw [e3, e1, hc1H h hh, hc1H _ hconj] at e2
    simpa [chiC_hinf hχ K j hh] using e2
  obtain ⟨z, hz, hzH, hzγ⟩ := solve ha hχ K s hs j hj γ hγ _ hO
  have hc2 := modify ha hχ (Gj K s) j (s + padicValInt l j) c1 hc1 z hz
  have key := vanish (Gj K s) (Hinf K) hle (fun g y => chiC χ j g * act g y)
    (fun g => by simp) _ hc2.1 hc2.2.2 γ hγ.1
    (hgen γ hγ).2.2
    (fun h hh => by simp [hc1H h hh, hzH h hh, chiC_hinf hχ K j hh])
    (by simp only [hzγ, sub_self])
  refine ⟨(l : PadicComplex l) ^ (s + padicValInt l j) * x 0 + z, ?_, fun g hg => ?_⟩
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hz)
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) norm_l_lt.le) (norm_nonneg _) (hx 0)
  · have := key g hg
    simp only [hc1def] at this
    simp only [map_add, map_mul, map_pow, map_natCast]
    linear_combination this
end GlobalTheory.Cyc.TwistKill
