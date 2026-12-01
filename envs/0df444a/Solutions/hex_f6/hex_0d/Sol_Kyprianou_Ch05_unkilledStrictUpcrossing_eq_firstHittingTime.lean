-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledStrictUpcrossing_eq_firstHittingTime
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:11:30.573101+00:00
-- url     : https://prove2.me/submissions/471a3d30-05fe-4534-9bae-02a9c253bb3c

import Mathlib
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
open Classical

theorem solution
    {Omega : Type} (Y : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal) (hDeath : ∀ w, death w = ⊤)
    (x : Real) (w : Omega) :
    strictUpcrossing Y death x w = Kyprianou.Ch03.firstHittingTime Y (Set.Ioi x) w := by
  unfold strictUpcrossing Kyprianou.Ch03.firstHittingTime
  congr 2
  ext t
  simp only [Set.mem_setOf_eq, hDeath, Set.mem_Ioi]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, WithTop.coe_lt_top t, h.2⟩⟩
