-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.lemma_model_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:43:14.589845+00:00
-- url     : https://prove2.me/submissions/4701200a-4bc3-41f0-b1b6-487143803f0b

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.LemmaEModelOfParts := by
  intro hLE hC hSI hFI hRO hI1 hJL hTP hJn
  obtain ⟨CR, Cd, CP, hCR, hCd, hCP, hS⟩ := hSI
  have h7 : 0 ≤ 2 * Real.exp 1 * √(LE.C7 CR Cd CP) := by positivity
  refine ⟨64 * (1 + 2 * Real.exp 1 * √(LE.C7 CR Cd CP)), 6 * (64 * (1 + 2 * Real.exp 1 * √(LE.C7 CR Cd CP))),
    by positivity, by positivity, ?_⟩
  intro P l L j lam α β c Ntot hSet hD hA hE hN hI w hAdm hw
  set C₂ := 64 * (1 + 2 * Real.exp 1 * √(LE.C7 CR Cd CP)) with hC₂
  have hC2 : 64 ≤ C₂ := by rw [hC₂]; nlinarith
  have hN1 : (1 : ℝ) ≤ Ntot := by exact_mod_cast (by omega : 1 ≤ Ntot)
  have hr : (1 : ℝ) ≤ ((P.r : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ P.r := Nat.cast_nonneg _
    nlinarith
  obtain ⟨_, h2, h3⟩ := hC P.k P.r Ntot C₂ (6 * C₂) (β - α) hN (by linarith) le_rfl hI
  have hLb1 : (Ntot : ℝ) ≤ C₂ * Ntot * ((P.r : ℝ) + 1) ^ 2 := by
    have : (Ntot : ℝ) * 1 ≤ Ntot * (C₂ * ((P.r : ℝ) + 1) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    nlinarith
  have hLb2 : 2 < C₂ * Ntot * ((P.r : ℝ) + 1) ^ 2 := by
    have : (64 : ℝ) * 1 * 1 ≤ C₂ * Ntot * ((P.r : ℝ) + 1) ^ 2 := by
      apply mul_le_mul (mul_le_mul hC2 hN1 (by norm_num) (by linarith)) hr (by norm_num) (by positivity)
    linarith
  have hH : Hyps P l L j lam α β (C₂ * Ntot * ((P.r : ℝ) + 1) ^ 2) Ntot :=
    ⟨hSet, hD, hA, hE, hN, hLb1, hLb2, h2, h3⟩
  have key := hLE CR Cd CP hCR hCd hCP C₂ le_rfl (6 * C₂) le_rfl
    (sysQ P l L j lam α β (C₂ * Ntot * ((P.r : ℝ) + 1) ^ 2) c Ntot) hN rfl hI
    (hRO P l L j lam α β _ c Ntot hH) (hI1 P l L j lam α β _ c Ntot hH) (hJL P l L j lam α β _ c Ntot hH)
    (hTP P l L j lam α β _ c Ntot hH) (fun w hw hl => hS P l L j lam α β _ c Ntot hH w hw hl)
    (hFI P l L j lam α β _ c Ntot hH)
  have := key w hAdm hw
  rw [hJn P l L j lam α β _ c Ntot] at this
  exact this
end Formalism.FourierDecayAlt.P
