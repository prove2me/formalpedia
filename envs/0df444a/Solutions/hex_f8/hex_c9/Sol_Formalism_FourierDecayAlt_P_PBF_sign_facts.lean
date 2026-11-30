-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.sign_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:01:56.988058+00:00
-- url     : https://prove2.me/submissions/165acfb6-8811-4405-84a5-081db2cfe7b0

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_3a.hex_54.Thm_Formalism_FourierDecayAlt_P_JCTx5_anti_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (U U' : ℕ → ℝ) (k l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ k)
    (hgap : ∀ i, 1 ≤ i → i ≤ k - 1 →
      U (i + 1) ≤ U i - 1 ∧ U' (i + 1) ≤ U' i - 1 ∧ U (i + 1) ≤ U' i - 1 ∧ U' (i + 1) ≤ U i - 1)
    (y : ℝ) (hy : U l + 2 ≤ -y ∧ -y ≤ U' l - 2) :
    (y + 1 / 2 + U l) * (y + 1 / 2 + U' l) < 0 ∧
      ∀ i, 1 ≤ i → i ≤ k → i ≠ l → 0 < (y + 1 / 2 + U i) * (y + 1 / 2 + U' i) := by
  have aU := Formalism.FourierDecayAlt.P.JCTx5.anti_of U k (fun i h1 h2 => by linarith [(hgap i h1 h2).1])
  have aU' := Formalism.FourierDecayAlt.P.JCTx5.anti_of U' k (fun i h1 h2 => by linarith [(hgap i h1 h2).2.1])
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨mul_neg_of_neg_of_pos (by linarith) (by linarith), fun i hi1 hi2 hil => ?_⟩
  rcases lt_or_gt_of_ne hil with h | h
  · have g := hgap i hi1 (by omega)
    have a1 := aU' (i + 1) l (by omega) (by omega) hlk
    exact mul_pos (by linarith [g.2.2.2]) (by linarith [g.2.1])
  · have g := hgap l hl1 (by omega)
    have a1 := aU (l + 1) i (by omega) (by omega) hi2
    have a2 := aU' (l + 1) i (by omega) (by omega) hi2
    exact mul_pos_of_neg_of_neg (by linarith [g.1]) (by linarith [g.2.2.2])
end Formalism.FourierDecayAlt.P.PBF
