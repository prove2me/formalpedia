-- Prove2me | solution 1 for GlobalTheory.Pst.StLat.betaD_dvd_of_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:40:13.682828+00:00
-- url     : https://prove2.me/submissions/2ead33b1-4426-4817-8bb9-c7f57b02e2fc

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariantStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_62.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BetaImageDeRhamPlusDvdOfLAdicResidues
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1d.hex_5f.Thm_GlobalTheory_MemLoc_thetaP_facts
import Theorems.hex_d6.hex_dc.Thm_GlobalTheory_Pst_NoLog_IsLogP_add
import Theorems.hex_07.hex_81.Thm_GlobalTheory_RingBasics_mem_OC
import Theorems.hex_a5.hex_ee.Thm_GlobalTheory_RingBasics_norm_p_lt
import Theorems.hex_ab.hex_f2.Thm_GlobalTheory_T_thetaBdRPlus_surjective_ker_units_equivariant
import Theorems.hex_12.hex_3b.Thm_IntegralComplexMem_Bridge_RingBasics_mem_OC
import Theorems.hex_34.hex_b5.Thm_NormPrimeLtOne_Bridge_RingBasics_norm_p_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.StLat
namespace GlobalTheory.Pst.StLat
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (ϖ : Per.Fl l), Per.kerP l = Ideal.span {beta ϖ} →
  (∀ n : ℕ, Per.FilP l n = Ideal.span {betaD ϖ ^ n}) →
  ∀ y : Per.BdRp l, (∀ k : ℕ, ∃ s ∈ Sg ϖ, betaD ϖ ∣ y - ((l : ℕ) : Per.BdRp l) ^ k * s) → betaD ϖ ∣ y := by
  intro l _ ϖ hk hF y hy
  obtain ⟨-, hker, hA, hD, -⟩ := GlobalTheory.MemLoc.thetaP_facts l
  have hb0 : Per.θP l (beta ϖ) = 0 := by
    rw [← RingHom.mem_ker, hker, hk]; exact Ideal.mem_span_singleton_self _
  have hb : Per.θD l (betaD ϖ) = 0 := by rw [betaD, hD, hb0]
  have hS : ∀ a ∈ Sa ϖ, Per.θP l a ∈ 𝓞_ℂ_[l] := by
    intro a ha
    change a ∈ Algebra.adjoin _ _ at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx, hb0]; exact zero_mem _
    | algebraMap r => rw [hA]; exact (Per.θ l r).2
    | add x z _ _ hx hz => rw [map_add]; exact add_mem hx hz
    | mul x z _ _ hx hz => rw [map_mul]; exact mul_mem hx hz
  have hs : ∀ s ∈ Sg ϖ, ‖Per.θD l s‖ ≤ 1 := by
    rintro _ ⟨a, ha, rfl⟩
    rw [hD]
    exact (GlobalTheory.RingBasics.mem_OC _).1 (hS a ha)
  have h0 : Per.θD l y = 0 := by
    have hle : ∀ k : ℕ, ‖Per.θD l y‖ ≤ ‖((l : ℕ) : ℂ_[l])‖ ^ k := by
      intro k
      obtain ⟨s, hsS, c, hc⟩ := hy k
      have h1 := congrArg (Per.θD l) hc
      rw [map_sub, map_mul, map_mul, hb, zero_mul, sub_eq_zero, map_pow, map_natCast] at h1
      rw [h1, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hs s hsS)
    exact norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (GlobalTheory.RingBasics.norm_p_lt (p := l))) hle)
  have hmem : y ∈ Per.FilP l 1 := ((GlobalTheory.T.thetaBdRPlus_surjective_ker_units_equivariant l).2.1 y).1 h0
  rw [hF 1, pow_one] at hmem
  exact Ideal.mem_span_singleton.1 hmem
end GlobalTheory.Pst.StLat
