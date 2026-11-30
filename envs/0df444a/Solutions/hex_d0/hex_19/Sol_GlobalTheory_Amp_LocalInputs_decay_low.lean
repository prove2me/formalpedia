-- Prove2me | solution 1 for GlobalTheory.Amp.LocalInputs.decay_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:29:42.490139+00:00
-- url     : https://prove2.me/submissions/f0604e0b-2988-4952-a9bc-a636a5bfe7c9

import Mathlib
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_6f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOneOfUniq
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OpnFrobCompare
import Definitions.hex_df.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocInOfUniqOfDecLow
import Theorems.hex_25.hex_b8.Thm_GlobalTheory_Amp_LocalInputs_opn_pos
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d4.hex_58.Thm_GlobalTheory_SOrb_CCBridge_opn_gN_compare
import Theorems.hex_f1.hex_d8.Thm_GlobalTheory_SOrb_CCBridge_rpow_compare


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LocalInputs
namespace GlobalTheory.Amp.LocalInputs
theorem _root_.solution (hD : Formalism.FourierDecayAlt.ThreeDimData.DecLow) {k r : ℕ} (hk : 1 ≤ k) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {σ : Mat k r → (H →L[ℂ] H)}
    (hl : IsHCParam lam) (hσ : IsDSHpk k r ε lam σ) (hg : GapAtLeast ε lam (((2 * r + k + 1 : ℕ) : ℝ) ^ 19))
    {P : Mat k r} (hP : IsCayleyU k r ε P) :
    Decay σ (lowKSub ε lam (fun g => σ (P⁻¹ * g * P))) (2 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 5) := by
  intro u hu v hv
  set n : ℝ := ((2 * r + k + 1 : ℕ) : ℝ) with hn
  have hr : 2 * ((r : ℝ) + 1) ≤ n := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [hn]; push_cast; linarith
  have hn2 : 2 ≤ n := by have : (0 : ℝ) ≤ r := by positivity
                         linarith
  have h13 : (120 : ℝ) ≤ n ^ 13 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn2 13)
  have h16 : (120 : ℝ) ≤ n ^ 16 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn2 16)
  have hh : 120 * n ^ 3 ≤ n ^ 19 := by
    have : n ^ 19 = n ^ 16 * n ^ 3 := by ring
    rw [this]; gcongr
  obtain ⟨C, hC⟩ := hD k r hk ε lam (n ^ 19) H σ hl hσ hg hh P hP u v hu hv
  have hs : Real.sqrt (2 * ((r : ℝ) + 1)) ≤ n := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hs0 : 0 < Real.sqrt (2 * ((r : ℝ) + 1)) := by positivity
  have he : 2 * n ^ 5 ≤ n ^ 19 / (8 * Real.sqrt (2 * ((r : ℝ) + 1))) := by
    rw [le_div_iff₀ (by positivity)]
    calc 2 * n ^ 5 * (8 * Real.sqrt (2 * ((r : ℝ) + 1))) ≤ 2 * n ^ 5 * (8 * n) := by gcongr
      _ = 16 * n ^ 6 := by ring
      _ ≤ n ^ 13 * n ^ 6 := by gcongr; linarith
      _ = _ := by ring
  obtain ⟨K, hK, hc⟩ := GlobalTheory.SOrb.CCBridge.opn_gN_compare k r
  refine ⟨|C| * K ^ |-(2 * n ^ 5)|, fun g hg => ?_⟩
  have h1 : 1 ≤ Formalism.FourierDecayAlt.B.gN g := Formalism.FourierDecayAlt.P.BetaSesquilinearity.gN_ge_one hg
  have h2 : Formalism.FourierDecayAlt.B.gN g ^ (-(2 * n ^ 5)) ≤ K ^ |-(2 * n ^ 5)| * opn g ^ (-(2 * n ^ 5)) :=
    GlobalTheory.SOrb.CCBridge.rpow_compare hK _ (by linarith) (opn_pos hg) (hc g).2 (hc g).1
  calc _ ≤ |C| * Formalism.FourierDecayAlt.B.gN g ^ (-(n ^ 19 / (8 * Real.sqrt (2 * ((r : ℝ) + 1))))) :=
        (hC g hg).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    _ ≤ |C| * Formalism.FourierDecayAlt.B.gN g ^ (-(2 * n ^ 5)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (abs_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
end GlobalTheory.Amp.LocalInputs
