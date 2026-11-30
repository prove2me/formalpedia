-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.LemmaHG.ivt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:07:30.125161+00:00
-- url     : https://prove2.me/submissions/9fe6f769-5420-4d5f-bde6-72b0d94dfc46

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Definitions.hex_25.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.LemmaHG
open GlobalTheory.CompanionTheory.RealCount.LemmaH
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCountG.LemmaHG
theorem _root_.solution (f : ℕ → ℤ) (c : ℕ) (t : ℤ) (h1 : t ≤ f c) : ∀ d, c ≤ d →
    (∀ i, c ≤ i → i < d → f i - 1 ≤ f (i + 1)) → f d ≤ t → ∃ i, c ≤ i ∧ i ≤ d ∧ f i = t := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    intro _ h2
    exact ⟨c, le_rfl, le_rfl, le_antisymm h2 h1⟩
  | succ d hd ih =>
    intro hs h2
    rcases eq_or_lt_of_le h2 with h3 | h3
    · exact ⟨d + 1, by omega, le_rfl, h3⟩
    · have h4 := hs d hd (by omega)
      obtain ⟨i, a, b, e⟩ := ih (fun i p q => hs i p (by omega)) (by omega)
      exact ⟨i, a, by omega, e⟩
end GlobalTheory.CompanionTheory.RealCountG.LemmaHG
