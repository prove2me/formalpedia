-- Prove2me | solution 1 for PositivityTheory.KReal.la_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:16:30.63409+00:00
-- url     : https://prove2.me/submissions/171f6de8-12e2-48b7-a523-acd56cea3758

import Definitions.hex_c9.hex_75.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreShape
import Definitions.hex_fa.hex_68.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCasW
import Definitions.hex_d2.hex_d7.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreComb
import Theorems.hex_9f.hex_93.Thm_PositivityTheory_KReal_nat_facts
import Theorems.hex_5a.hex_bd.Thm_PositivityTheory_KReal_rat_facts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
namespace PositivityTheory.KReal
theorem _root_.solution {D : RealData} (h : D.Hyp) :
    (fun x => laNeg D.P' D.Q' D.R D.S (nD D) (mD D) x + (D.κ : ℚ) / 2) =
      fun x => laPos D.P D.Q D.R D.S (nD D) (mD D) x + 0 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := nat_facts h
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, -⟩ := rat_facts h
  funext x
  rcases x with k | l
  · simp only [laNeg, laPos, cPair]
    by_cases hk : (k : ℕ) < D.P
    · rw [if_pos hk, if_neg (by omega)]; linarith
    · rw [if_neg hk, if_pos (by omega)]; linarith
  · simp only [laNeg, laPos, cPair]
    by_cases hk : (l : ℕ) < D.Q
    · rw [if_pos hk, if_neg (by omega)]; linarith
    · rw [if_neg hk, if_pos (by omega)]; linarith
end PositivityTheory.KReal
