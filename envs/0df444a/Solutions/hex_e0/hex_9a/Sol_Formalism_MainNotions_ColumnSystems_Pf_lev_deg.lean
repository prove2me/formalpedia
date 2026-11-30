-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.lev_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:36:49.305956+00:00
-- url     : https://prove2.me/submissions/c96afc6c-cf95-4d1e-83ab-042e71412e1d

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Theorems.hex_02.hex_e7.Thm_Formalism_MainNotions_ColumnSystems_Pf_tieSum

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
open Formalism.MainNotions.G Function
variable {s r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ) (b : SegBlock s r)
    (jl : Fin S.t → ℕ) (jp : ℕ) (a : Fin (2 * s + 1)) :
    ((blockData p S aTop aPlus m b).lettersAt jl jp).deg a =
      (segChain p S aTop b).deg a - jE S jl (a.val / 2) - (if a.val = 2 * s then jp else 0) := by
  have e1 := tieSum S jl a.val
  have e2 : (if a = (⟨2 * s, by omega⟩ : Fin (2 * s + 1)) then jp else 0) = (if a.val = 2 * s then jp else 0) := by
    by_cases h : a.val = 2 * s
    · rw [if_pos (Fin.ext h), if_pos h]
    · rw [if_neg (fun h' => h (congrArg Fin.val h')), if_neg h]
  show (segChain p S aTop b).deg a -
      (∑ l : Fin S.t, if a.val = 2 * (S.sigma + l.val) ∨ a.val = 2 * (S.sigma + l.val) + 1 then jl l else 0) -
      (if a = (⟨2 * s, by omega⟩ : Fin (2 * s + 1)) then jp else 0) = _
  rw [e1, e2]
end Formalism.MainNotions.ColumnSystems.Pf
