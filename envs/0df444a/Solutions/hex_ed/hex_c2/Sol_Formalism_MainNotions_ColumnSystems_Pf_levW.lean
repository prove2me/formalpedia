-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.levW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:45:07.258722+00:00
-- url     : https://prove2.me/submissions/befa21e1-8c50-43c6-96e6-adcfc5a32c86

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Theorems.hex_e0.hex_9a.Thm_Formalism_MainNotions_ColumnSystems_Pf_lev_deg
import Theorems.hex_61.hex_66.Thm_Formalism_MainNotions_ColumnSystems_Pf_segment_chain_degree_even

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
    (jl : Fin S.t → ℕ) (jp : ℕ) (i : Fin s) :
    ((blockData p S aTop aPlus m b).lettersAt jl jp).deg ⟨2 * i.val, by omega⟩ =
      (if i.val < S.sigma then b.w i else b.o i) - jE S jl i.val := by
  rw [lev_deg, segment_chain_degree_even p S aTop b ⟨2 * i.val, by omega⟩ i rfl]
  have h1 : (⟨2 * i.val, by omega⟩ : Fin (2 * s + 1)).val / 2 = i.val := by
    show 2 * i.val / 2 = i.val
    omega
  have h2 : ¬ ((⟨2 * i.val, by omega⟩ : Fin (2 * s + 1)).val = 2 * s) := by
    show ¬ (2 * i.val = 2 * s)
    have := i.2
    omega
  rw [h1, if_neg h2, Nat.sub_zero]
end Formalism.MainNotions.ColumnSystems.Pf
