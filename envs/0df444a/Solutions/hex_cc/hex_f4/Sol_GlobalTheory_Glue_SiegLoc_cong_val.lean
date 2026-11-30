-- Prove2me | solution 1 for GlobalTheory.Glue.SiegLoc.cong_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:05:57.066496+00:00
-- url     : https://prove2.me/submissions/c6c701a9-5f4d-4eeb-89bf-ff9322fe9286

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_26.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPow
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDlog
import Definitions.hex_e6.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDlogCoef
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement
import Definitions.hex_f5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePowStatement
import Definitions.hex_b4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficientsStatement
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_45.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgZpOfPow
import Definitions.hex_c2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogCoordsUnitValueTwoVariableIntegralExpansion
import Theorems.hex_3f.hex_5c.Thm_GlobalTheory_Glue_SiegLoc_isAlgZp_int
import Theorems.hex_3e.hex_ef.Thm_GlobalTheory_Glue_SiegLoc_zpow_emod
import Theorems.hex_ef.hex_3a.Thm_GlobalTheory_Glue_SiegLoc_coeff_mul_finsum
import Theorems.hex_c3.hex_da.Thm_GlobalTheory_Glue_SiegLoc_cong_sum
import Theorems.hex_7b.hex_e6.Thm_GlobalTheory_Glue_EvRing_ev_ring
import Theorems.hex_a4.hex_47.Thm_GlobalTheory_Glue_EvTwist_isInt_of_pow
import Theorems.hex_ed.hex_51.Thm_GlobalTheory_K5_Basic_isInt_intCast
import Theorems.hex_0d.hex_24.Thm_GlobalTheory_KumDlog_IsDer_pow
import Theorems.hex_76.hex_fd.Thm_GlobalTheory_T_evalSeries_cong_iff_coeff_and_isUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.SiegLoc
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.Glue.SiegLoc
theorem _root_.solution (hc : IsClo p Ω) {T : GlobalTheory.K5.Tower p Ω} {L : ℕ} {ψ : O0 p →+* Ω} (hψ : IsReb T L ψ) (g A : ℤ)
    (θ v : ℤ → ℤ → ℤ) (S : ℤ → Finset ℤ) (cU cE : ℤ → Ω) (x x' z z' y y' : Ω)
    (hv : ∀ k r, θ k r ≠ 0 → (p : ℤ) ^ L ∣ v k r - A * k)
    (hE : ∀ r, ∑ k ∈ S r, ((k * θ k r : ℤ) : Ω) * T.ζ L ^ (g * k) = -∑ᶠ i : ℤ, cE i * cU (r - i))
    (hx : Ev ψ cU x x') (hz : Ev ψ cE z z')
    (hy : Ev ψ (fun r => ∑ k ∈ S r, (v k r : Ω) * (θ k r : Ω) * T.ζ L ^ (g * k)) y y') :
    Cong p L (y + A * (z * x)) 0 := by
  have hN : 0 < p ^ L := pow_pos hp.out.pos L
  have hζ : T.ζ L ^ p ^ L = 1 := (T.prim L).pow_eq_one
  obtain ⟨R1, R2⟩ := EvRing.ev_ring p Ω hc T L ψ hψ
  obtain ⟨U, rfl⟩ := (R2 _ _ _ hx).2.2.1
  obtain ⟨E, rfl⟩ := (R2 _ _ _ hz).2.2.1
  obtain ⟨Y, hY⟩ := (R2 _ _ _ hy).2.2.1
  have h1 := (R2 _ _ _ (R1 E U _ _ _ _ hz hx).1).2.2.2.2.1 (A : Ω) (Basic.isInt_intCast _) (isAlgZp_int _)
  obtain ⟨V, hV⟩ := (R2 _ _ _ h1).2.2.1
  rw [← hV] at h1
  rw [← hY] at hy
  refine ((GlobalTheory.T.evalSeries_cong_iff_coeff_and_isUnit p Ω hc T L ψ hψ L _ _ _ (R1 Y V _ _ _ _ hy h1).2.1).1).2 fun r => ?_
  have e : (Y + V).coeff r = ∑ k ∈ S r, (((v k r - A * k) * θ k r : ℤ) : Ω) * T.ζ L ^ (g * k) := by
    rw [HahnSeries.coeff_add, hY, hV]
    simp only
    rw [coeff_mul_finsum, ← neg_eq_iff_eq_neg.2 (hE r), mul_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  rw [e]
  refine cong_sum _ (fun k => (v k r - A * k) * θ k r) _ (fun k => ?_) fun k => ?_
  · rw [zpow_emod hN hζ]
    exact IsIntegral.pow (EvTwist.isInt_of_pow hN hζ) _
  · by_cases h : θ k r = 0
    · simp [h]
    · exact Dvd.dvd.mul_right (hv k r h) _
end GlobalTheory.Glue.SiegLoc
