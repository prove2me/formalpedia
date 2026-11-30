-- Prove2me | solution 1 for Formalism.L2.Th1.D.BrC.all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:23:05.438724+00:00
-- url     : https://prove2.me/submissions/b2fc9c99-f9cc-4244-b143-38b04e5b59c9

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_76.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_CoboundaryCommutesHomomorphism
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_4a.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversal
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_ConstantCoeffVecConsPairEqZero
import Definitions.hex_5f.hex_df.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Closure
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Theorems.hex_d5.hex_7a.Thm_Formalism_L2_Th1_D_BrC_logPair
import Theorems.hex_39.hex_3e.Thm_Formalism_L2_Th1_D_BrC_norm_unitO
import Theorems.hex_60.hex_30.Thm_Formalism_L2_Th1_D_BrC_norm_two
import Theorems.hex_a4.hex_f6.Thm_Formalism_L2_Th1_D_BrC_mem_closure_nat
import Theorems.hex_7f.hex_82.Thm_Formalism_L2_Th1_D_BrC_lawLog
import Theorems.hex_b0.hex_5a.Thm_Formalism_L2_Th1_D_BrC_endInt
import Theorems.hex_c0.hex_25.Thm_Formalism_L2_Th1_D_BrC_phNorm_iff
import Theorems.hex_51.hex_40.Thm_Formalism_L2_Th1_D_BrC_two_units
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b4.hex_b8.Thm_Formalism_L2_Th1_C_endoAll
import Theorems.hex_f3.hex_9c.Thm_Formalism_L2_Th1_C_first_level_from_universal_holds
import Theorems.hex_6b.hex_79.Thm_Formalism_L2_Th1_C_unit_ball_closed
import Theorems.hex_21.hex_7e.Thm_Formalism_L2_Th1_D_sigma_isometry
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 in3 cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.D.BrC
variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable [CharZero K]
namespace Formalism.L2.Th1.D.BrC
theorem _root_.solution {l : ℕ} {σ : K →+* K} (hU : UnrOK K l σ) {F : MvPowerSeries (Fin 2) K}
    (hF : IsLawOfLog l F) {ph : PowerSeries K} (hph : PowerSeries.constantCoeff ph = 0)
    (hF1 : F1 F (cob F ph))
    (hN : ∀ α : K, ‖α‖ = 1 → σ (σ α) = α → NormRel l σ ph α) :
    C.Frame (Formalism.G.unitBall K) (lgF K l) (expF K l) ph ∧
    C.F1 (Formalism.G.unitBall K) (lgF K l) (expF K l) ph ∧
    F = C.fadd (lgF K l) (expF K l) (MvPowerSeries.X 0) (MvPowerSeries.X 1) ∧
    ∀ α : K, ‖α‖ ≤ 1 → σ (σ α) = α →
      C.PhNormAt (Formalism.G.unitBall K) (lgF K l) (expF K l) ph α (σ α) ∧
      C.AdjAt (Formalism.G.unitBall K) (lgF K l) (expF K l) ph α (σ α) := by
  have hl : 2 ≤ l := by have := hU.2.1; omega
  have hLP := logPair (K := K) hl
  have hLL := lawLog hl hF
  obtain ⟨hFeq, hFG, hF1C⟩ := Formalism.L2.Th1.C.first_level_from_universal_holds K F (lgF K l) (expF K l) ph hLP hLL hph hF1.2.1
  have hFrame : C.Frame (Formalism.G.unitBall K) (lgF K l) (expF K l) ph := ⟨hLP, hFG, hph⟩
  refine ⟨hFrame, hF1C, hFeq, ?_⟩
  have hiso := sigma_isometry K l σ hU
  have hσ1 : ∀ a : K, ‖a‖ ≤ 1 → ‖σ a‖ ≤ 1 := fun a ha => by rw [hiso a]; exact ha
  letI : StarRing (Osub σ) := starO hσ1
  have hσc : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ hiso).continuous
  have hcs : Continuous (star : Osub σ → Osub σ) :=
    (hσc.comp continuous_subtype_val).subtype_mk _
  have hfix : ∀ z : Osub σ, star z = z →
      (Osub σ).subtype z ∈ closure (Set.range (fun n : ℤ => (n : K))) := fun z hz => by
    have h1 : σ (z : K) = z := congrArg Subtype.val hz
    refine closure_mono (fun y hy => ?_) (mem_closure_nat hU (mem_Osub.1 z.2).1 h1)
    obtain ⟨n, rfl⟩ := hy
    exact ⟨n, by simp⟩
  have hinv2 : (2 : K)⁻¹ ∈ Formalism.G.unitBall K := by
    show ‖(2 : K)⁻¹‖ ≤ 1
    rw [norm_inv, norm_two hU, inv_one]
  have hu2 : IsUnit (2 : Osub σ) :=
    ⟨unitO (a := 2) (norm_two hU) (by simp [map_ofNat]), Subtype.ext (by show (2 : K) = _; first | rfl | norm_num | push_cast; rfl)⟩
  have hDn : ∀ a ∈ Set.range (fun u : (Osub σ)ˣ => (u : Osub σ)),
      C.EndInt (Formalism.G.unitBall K) (lgF K l) (expF K l) ((Osub σ).subtype a) ∧
      C.PhNormAt (Formalism.G.unitBall K) (lgF K l) (expF K l) ph ((Osub σ).subtype a) ((Osub σ).subtype (star a)) := by
    rintro a ⟨u, rfl⟩
    have hn := norm_unitO u
    have hs := (mem_Osub.1 (u : Osub σ).2).2
    exact ⟨endInt hU hn.le hs, (phNorm_iff (l := l) (σ := σ) ph _).2 (hN _ hn hs)⟩
  have key := Formalism.L2.Th1.C.endoAll K (Formalism.G.unitBall K) (Formalism.L2.Th1.C.unit_ball_closed K)
    (lgF K l) (expF K l) ph hFrame hF1C (Osub σ) (Osub σ).subtype continuous_subtype_val hcs hfix
    hinv2 hu2 (two_units hU) (Set.range (fun u : (Osub σ)ˣ => (u : Osub σ)))
    (fun u => subset_closure ⟨u, rfl⟩) hDn
  intro α hα hs
  obtain ⟨-, h2, h3⟩ := key ⟨α, mem_Osub.2 ⟨hα, hs⟩⟩
  exact ⟨h2, h3⟩
end Formalism.L2.Th1.D.BrC
