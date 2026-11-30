-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.sb_normSq_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T05:30:59.276246+00:00
-- url     : https://prove2.me/submissions/c965e498-9514-4dff-8d62-d996506767e3

import Definitions.hex_2a.hex_dc.Def_ReciprocityTheory_SemistableReduction_ShareSt
import Definitions.hex_49.hex_64.Def_ReciprocityTheory_SemistableReduction_Unipotent
import Definitions.hex_35.hex_0d.Def_ReciprocityTheory_SemistableReduction_ShareBallA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Matrix NumberField
open scoped ComplexOrder MatrixOrder
namespace ReciprocityTheory.MultiplicativeHeights
theorem _root_.solution {r : ℕ} {v : Fin r → ℂ} (hv : v ≠ 0) : 0 < normSq v := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ => by positivity)
    ⟨k, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hk) 2⟩
end ReciprocityTheory.MultiplicativeHeights
