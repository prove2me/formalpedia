-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.colH_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:38:16.486042+00:00
-- url     : https://prove2.me/submissions/85190d29-340a-4642-bf7f-a0d865d349d9

import Definitions.hex_e6.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_KillKcolTau
import Definitions.hex_b7.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_MemColRangeOfLeEntry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {R : Type} [CommRing R] {N r : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution {μ : Fin r → ℤ} {c : ℤ} (h : ∀ m, c ≤ μ m) : colH μ c = r := by
  unfold colH
  rw [Finset.filter_true_of_mem fun m _ => h m, Finset.card_univ, Fintype.card_fin]
end Formalism.MainNotions.SelectionLemmas.Pf
