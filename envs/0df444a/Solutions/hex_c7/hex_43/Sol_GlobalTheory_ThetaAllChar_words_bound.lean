-- Prove2me | solution 1 for GlobalTheory.ThetaAllChar.words_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:29:59.830489+00:00
-- url     : https://prove2.me/submissions/0087985b-9783-4972-baa5-cd17add60313

import Mathlib
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDescendPeriodicTrig
import Definitions.hex_72.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierCoeffMulCharConvAndHasDerivAt
import Definitions.hex_c1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanPeriodicIndepOfCovolumeOne
import Definitions.hex_86.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SetIntegralPosOfPeriodicNonneg
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Theorems.hex_43.hex_89.Thm_GlobalTheory_ThetaAllChar_word_bound
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
open GlobalTheory GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem solution (hψ : IsExpChar ψ) {g : WO S T → ℂ} (hg : IsThetaFunO ψ S T g) (W : List (List (ℝ →+ WO S T)))
    (hW : ∀ Ls ∈ W, ∀ L ∈ Ls, IsRealDir L) :
    ∃ (Ms : List (List (ℝ →+ WO S T))) (C : ℝ), 0 ≤ C ∧ (∀ M ∈ Ms, ∀ L ∈ M, IsRealDir L) ∧
      ∀ Φ, IsThetaFunO 1 S T Φ → ∀ B : ℝ, 0 ≤ B → (∀ M ∈ Ms, ∀ w, ‖dHeisWord 1 S T M Φ w‖ ≤ B) →
        ∀ Ls ∈ W, ∀ w, ‖dHeisWord ψ S T Ls (Φ * g) w‖ ≤ C * B := by
  induction W with
  | nil => exact ⟨[], 0, le_rfl, by simp, fun _ _ _ _ _ _ hLs _ => by simp at hLs⟩
  | cons Ls W ih =>
    obtain ⟨Ms1, C1, hC1, hM1, h1⟩ := word_bound hψ Ls (hW Ls (by simp)) g hg
    obtain ⟨Ms2, C2, hC2, hM2, h2⟩ := ih (fun Ls' h' => hW Ls' (by simp [h']))
    refine ⟨Ms1 ++ Ms2, C1 + C2, add_nonneg hC1 hC2, ?_, ?_⟩
    · intro M hM
      rcases List.mem_append.1 hM with h | h
      exacts [hM1 M h, hM2 M h]
    · intro Φ hΦ B hB hΦB Ls' hLs' w
      rcases List.mem_cons.1 hLs' with rfl | h
      · calc _ ≤ C1 * B := h1 Φ hΦ B hB (fun M hM => hΦB M (List.mem_append_left _ hM)) w
          _ ≤ (C1 + C2) * B := by nlinarith
      · calc _ ≤ C2 * B := h2 Φ hΦ B hB (fun M hM => hΦB M (List.mem_append_right _ hM)) Ls' h w
          _ ≤ (C1 + C2) * B := by nlinarith
