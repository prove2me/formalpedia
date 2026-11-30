-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_biSet_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:36:06.240385+00:00
-- url     : https://prove2.me/submissions/dba52942-3f33-434a-ba4d-a79262d5bebc

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {N r K : ℕ} {b' b'' c' c'' : Fin N → ℕ} (h : ¬ (b' = c' ∧ b'' = c'')) :
    Disjoint (biSet (r := r) (K := K) c' c'') (biSet (r := r) (K := K) b' b'') := by
  rw [Set.disjoint_left]
  intro mm h1 h2
  exact h ⟨funext fun i => ((h2 i).1.symm.trans (h1 i).1), funext fun i => ((h2 i).2.symm.trans (h1 i).2)⟩
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
