-- Prove2me | solution 1 for GlobalTheory.AbsDifferent.abs_different
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:06:52.28652+00:00
-- url     : https://prove2.me/submissions/2b1c11b8-35db-4849-953b-1219f92d159d

import Mathlib
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_4b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuation
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthDvdOfNeZero
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBound
import Theorems.hex_52.hex_1e.Thm_GlobalTheory_AbsDifferent_natCast_mem_smallIdeal
import Theorems.hex_d6.hex_91.Thm_GlobalTheory_AbsDifferent_smallIdeal_isPrime
import Theorems.hex_84.hex_c3.Thm_GlobalTheory_AbsDifferent_abs_eq_pow
import Theorems.hex_5e.hex_b9.Thm_GlobalTheory_AbsDifferent_intValuation_natCast
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_0f.hex_d9.Thm_GlobalTheory_HTConst_exists_intValuation_eq
import Theorems.hex_78.hex_44.Thm_GlobalTheory_ShFam_Pad_multiplicity_different_eq
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Toroidal_IsMonomial_nonneg
import Theorems.hex_a7.hex_1e.Thm_GlobalTheory_VB_IsMaxSubDeg_nonneg
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.AbsDifferent
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] {w : AbsoluteValue K ℝ}
variable (hw : IsNonarchimedean w) (φ : E →+* K)
include hw
namespace GlobalTheory.AbsDifferent
theorem _root_.solution [IsGalois ℚ E] {p : ℕ} (hp : p.Prime) (hp1 : w (p : K) < 1) :
    (∀ d ∈ differentIdeal ℤ (𝓞 E), w (φ (algebraMap (𝓞 E) E d)) ≤ w (p : K) ^ GlobalTheory.ShFam.Pad.vDiff E p) ∧
    ∃ d ∈ differentIdeal ℤ (𝓞 E), w (φ (algebraMap (𝓞 E) E d)) = w (p : K) ^ GlobalTheory.ShFam.Pad.vDiff E p := by
  have hp0 : (p : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let P : HeightOneSpectrum (𝓞 E) := ⟨smallIdeal hw φ, smallIdeal_isPrime hw φ, fun h => by
    have h1 := natCast_mem_smallIdeal hw φ hp1
    rw [h, Ideal.mem_bot] at h1
    exact hp0 h1⟩
  have hP : P.asIdeal = smallIdeal hw φ := rfl
  have hpw : (p : 𝓞 E) ∈ P.asIdeal := natCast_mem_smallIdeal hw φ hp1
  clear_value P
  have hM := GlobalTheory.ShFam.Pad.multiplicity_different_eq E hp P hpw
  set M := multiplicity P.asIdeal (differentIdeal ℤ (𝓞 E)) with hMdef
  have hval := intValuation_natCast hp P hpw
  set e := Formalism.BasicNotions.eWL E P with hedef
  obtain ⟨π, hπ⟩ := P.intValuation_exists_uniformizer
  set t := w (φ (algebraMap (𝓞 E) E π)) with htdef
  have ht0 : 0 ≤ t := w.nonneg _
  have ht1 : t ≤ 1 := abs_le_one hw φ π
  have hte : w (p : K) = t ^ e := by
    have h1 := abs_eq_pow hw φ P hP hπ hp0 hval
    rw [map_natCast, map_natCast] at h1
    exact h1
  have hT : w (p : K) ^ GlobalTheory.ShFam.Pad.vDiff E p = t ^ M := by
    rw [hte, ← Real.rpow_natCast t e, ← Real.rpow_mul ht0, ← hM, Real.rpow_natCast]
  rw [hT]
  have hD0 : differentIdeal ℤ (𝓞 E) ≠ ⊥ := differentIdeal_ne_bot
  have hfin : FiniteMultiplicity P.asIdeal (differentIdeal ℤ (𝓞 E)) :=
    FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact P.isPrime.ne_top) hD0
  have hle : differentIdeal ℤ (𝓞 E) ≤ P.asIdeal ^ M := Ideal.le_of_dvd (pow_multiplicity_dvd _ _)
  have hnle : ¬ differentIdeal ℤ (𝓞 E) ≤ P.asIdeal ^ (M + 1) := fun h =>
    hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self M) (Ideal.dvd_iff_le.2 h)
  obtain ⟨d0, hd0, hk0⟩ := SetLike.not_le_iff_exists.1 hnle
  refine ⟨fun d hd => ?_, d0, hd0, ?_⟩
  · by_cases h0 : d = 0
    · rw [h0, map_zero, map_zero, map_zero]
      exact pow_nonneg ht0 _
    obtain ⟨n, hn⟩ := GlobalTheory.HTConst.exists_intValuation_eq P h0
    have hMn : M ≤ n := by
      have := (P.intValuation_le_pow_iff_mem _ M).2 (hle hd)
      rw [hn, WithZero.exp_le_exp] at this
      omega
    rw [abs_eq_pow hw φ P hP hπ h0 hn]
    exact pow_le_pow_of_le_one ht0 ht1 hMn
  · have h0 : d0 ≠ 0 := fun h => hk0 (h ▸ Submodule.zero_mem _)
    obtain ⟨n, hn⟩ := GlobalTheory.HTConst.exists_intValuation_eq P h0
    have hMn : M ≤ n := by
      have := (P.intValuation_le_pow_iff_mem _ M).2 (hle hd0)
      rw [hn, WithZero.exp_le_exp] at this
      omega
    have hnM : n < M + 1 := by
      by_contra hc
      push_neg at hc
      apply hk0
      refine (P.intValuation_le_pow_iff_mem _ (M + 1)).1 ?_
      rw [hn, WithZero.exp_le_exp]
      push_cast
      omega
    rw [abs_eq_pow hw φ P hP hπ h0 hn, show n = M by omega]
end GlobalTheory.AbsDifferent
