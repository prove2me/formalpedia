-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pfa_rho_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:16:01.418045+00:00
-- url     : https://prove2.me/submissions/62448ae0-44e5-4cf6-ba71-a6bbc4be0945

import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
import Definitions.hex_f1.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfSLine
import Definitions.hex_ae.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeOfStd
import Theorems.hex_ca.hex_74.Thm_Formalism_MainNotions_ColumnSystems_Pf_pfa_prev_real
import Theorems.hex_1b.hex_30.Thm_Formalism_MainNotions_ColumnSystems_Pf_pair_top
import Theorems.hex_8d.hex_cc.Thm_Formalism_MainNotions_ColumnSystems_Pf_pf_rho_le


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
theorem _root_.solution [NeZero r] (hP : IsPair A Ai Ci mu lam) (q : ℝ)
    (hN : ∀ i : Fin s, (∑ l : Fin s, if l.val < i.val then (Ai l : ℝ) else 0) ≤ q * Ai i) (i : Fin s) :
    ((pairRho mu i.val : ℤ) : ℝ) ≤ (Ai i : ℝ) * (1 + q) := by
  have h1 := pf_rho_le hP.1 i
  have h2 := pfa_prev_real hP i
  have h3 : ((pairW mu i.val : ℤ) : ℝ) ≤ (Ai i : ℝ) := by exact_mod_cast (pair_top hP.1 i).2.2.2.1
  have h4 := (Int.cast_le (R := ℝ)).2 h1
  push_cast at h4
  have h5 := hN i
  nlinarith
end Formalism.MainNotions.ColumnSystems.Pf
