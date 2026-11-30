-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.lamAbs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:12:20.796951+00:00
-- url     : https://prove2.me/submissions/34a486eb-964f-41a7-9066-6a02011b566c

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open scoped ENNReal
open Formalism.MainNotions.S MeasureTheory Matrix
open scoped InnerProductSpace ComplexOrder
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution {N : ℕ} (lam : Fin N → ℝ) : 0 ≤ lamAbs lam :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _
end Formalism.MainNotions.StandardLattice
