-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pfa_prev_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:05:02.084149+00:00
-- url     : https://prove2.me/submissions/dd02e3bd-2c30-4bee-9ea6-83a674432e32

import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
import Definitions.hex_f1.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfSLine
import Definitions.hex_ae.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeOfStd
import Theorems.hex_1b.hex_30.Thm_Formalism_MainNotions_ColumnSystems_Pf_pair_top
import Theorems.hex_d1.hex_7a.Thm_Formalism_MainNotions_ColumnSystems_Pf_pf_prev_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} {lam : Fin r → ℤ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution [NeZero r] (hP : IsPair A Ai Ci mu lam) (i : Fin s) :
    ((mu ⟨2 * i.val + 1, by omega⟩ (0 : Fin r).succ : ℤ) : ℝ) ≤
      ∑ l : Fin s, if l.val < i.val then (Ai l : ℝ) else 0 := by
  have h1 := pf_prev_le hP.1 i.val (by omega)
  have h2 : (∑ x : Fin s, if x.val < i.val then pairW mu x.val else 0) ≤
      ∑ x : Fin s, if x.val < i.val then (Ai x : ℤ) else 0 :=
    Finset.sum_le_sum fun x _ => by
      split_ifs
      · exact (pair_top hP.1 x).2.2.2.1
      · exact le_rfl
  have h3 := le_trans h1 h2
  have h4 := (Int.cast_le (R := ℝ)).2 h3
  push_cast at h4
  convert h4 using 2 with x
end Formalism.MainNotions.ColumnSystems.Pf
