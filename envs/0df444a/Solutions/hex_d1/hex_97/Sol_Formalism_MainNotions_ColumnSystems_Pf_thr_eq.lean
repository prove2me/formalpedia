-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.thr_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T18:41:25.41499+00:00
-- url     : https://prove2.me/submissions/82181c2b-4519-4654-8828-ae5a854c8a0a

import Definitions.hex_2e.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SegmentBlockOfMonomial
import Definitions.hex_36.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_YcondCongr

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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {s r : ℕ} (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (mu : ℝ) (b : SegBlock s r) (k : Fin (S.t + 1)) :
    (blockData p S aTop aPlus mu b).T.thr k = ((⌊((cap p S b (capIdx S k) : ℤ) : ℝ) - mu⌋ : ℤ) : WithTop ℤ) := by
  show (segmentCapacities p S b k).map (fun x : ℤ => ⌊(x : ℝ) - mu⌋) = _
  unfold segmentCapacities capIdx
  split_ifs with h <;> rfl
end Formalism.MainNotions.ColumnSystems.Pf
