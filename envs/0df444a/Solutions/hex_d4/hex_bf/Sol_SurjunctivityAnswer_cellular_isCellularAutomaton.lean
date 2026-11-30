-- Prove2me | solution 1 for SurjunctivityAnswer.cellular_isCellularAutomaton
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:29:05.260163+00:00
-- url     : https://prove2.me/submissions/3b3a4176-26ae-4c13-85da-9369a3ecd32e

import Definitions.hex_b9.hex_41.Def_GottschalkSurjunctivity_Defs
import Definitions.hex_e3.hex_e9.Def_OddKaplansky
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Constructions

namespace SurjunctivityAnswer

theorem _root_.solution (K G : Type) [Field K] [Group G]
    (d : MonoidAlgebra K G) :
    GottschalkSurjunctivity.IsCellularAutomaton G (OAI.OddKaplansky.cellular d) := by
  classical
  refine ⟨d.coeff.support, fun y => ∑ s ∈ d.coeff.support.attach, d.coeff s * y s, ?_⟩
  intro x g
  unfold OAI.OddKaplansky.cellular Finsupp.sum
  exact (Finset.sum_attach _ _).symm


end SurjunctivityAnswer
