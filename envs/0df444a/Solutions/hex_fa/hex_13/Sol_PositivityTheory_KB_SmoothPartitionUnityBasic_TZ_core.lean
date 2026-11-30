-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:08.783281+00:00
-- url     : https://prove2.me/submissions/24bedb53-0d27-4892-85b6-f2903247f62e

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
import Theorems.hex_c9.hex_cd.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_mz_apply
import Theorems.hex_98.hex_e9.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_uni_pd
import Theorems.hex_af.hex_62.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_uni_dual
import Theorems.hex_63.hex_80.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_uni_cov
import Theorems.hex_6c.hex_33.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_complete
import Theorems.hex_cd.hex_ed.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_sch_pd
import Theorems.hex_8e.hex_75.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_sch_dual
import Theorems.hex_24.hex_a7.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_sch_cov

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
theorem _root_.solution (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (SV : ∀ (n : ℕ) (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), G.PosDef → ∀ δ : ℝ, 0 < δ →
      Dual G δ → ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧ cz v ⬝ᵥ (G *ᵥ cz v) ≤ T n / δ) :
    ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ G : Matrix (Fin d) (Fin d) ℝ, G.PosDef → ∀ δ : ℝ, 0 < δ →
      Dual G δ → Cov G (C / δ) := by
  intro d
  induction d with
  | zero =>
    refine ⟨1, one_pos, fun G _ δ hδ _ p => ⟨0, ?_⟩⟩
    simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  | succ d ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    have hTd := hT d
    refine ⟨C + T d / 4, by positivity, ?_⟩
    intro G hG δ hδ hD
    obtain ⟨v, hv0, hv⟩ := SV d G hG δ hδ hD
    obtain ⟨U, V, m, hUV, hVU, hm, hvU⟩ := complete v hv0 0
    have hG' := uni_pd U V hVU G hG
    have hD' := uni_dual U V hUV hVU G hG δ hD
    have hq0 : ((mz U)ᵀ * G * mz U) 0 0 =
        cz (fun i => U i 0) ⬝ᵥ (G *ᵥ cz (fun i => U i 0)) := by
      simp only [Matrix.mul_apply, transpose_apply, mz_apply, dotProduct, mulVec, cz,
        Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hcv : cz v = (m : ℝ) • cz (fun i => U i 0) := by
      subst hvU
      funext i
      simp [cz]
    have hQ : cz v ⬝ᵥ (G *ᵥ cz v) =
        (m : ℝ) ^ 2 * (cz (fun i => U i 0) ⬝ᵥ (G *ᵥ cz (fun i => U i 0))) := by
      rw [hcv, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ m ^ 2 := by
        have ha := Int.one_le_abs hm
        rw [← sq_abs]
        nlinarith
      exact_mod_cast h1
    have hQ0 : 0 ≤ cz (fun i => U i 0) ⬝ᵥ (G *ᵥ cz (fun i => U i 0)) := by
      simpa using hG.posSemidef.dotProduct_mulVec_nonneg (cz (fun i => U i 0))
    have h00 : ((mz U)ᵀ * G * mz U) 0 0 ≤ T d / δ := by
      rw [hq0]
      calc _ ≤ (m : ℝ) ^ 2 * (cz (fun i => U i 0) ⬝ᵥ (G *ᵥ cz (fun i => U i 0))) :=
            le_mul_of_one_le_left hQ0 hm1
        _ = _ := hQ.symm
        _ ≤ T d / δ := hv
    have hcov := sch_cov _ hG' _ (hC _ (sch_pd _ hG') δ hδ (sch_dual _ hG' δ hD'))
    apply uni_cov U V hUV G
    intro p
    obtain ⟨c, hc⟩ := hcov p
    refine ⟨c, hc.trans ?_⟩
    have e : (C + T d / 4) / δ = C / δ + T d / δ / 4 := by ring
    rw [e]
    linarith
end PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
