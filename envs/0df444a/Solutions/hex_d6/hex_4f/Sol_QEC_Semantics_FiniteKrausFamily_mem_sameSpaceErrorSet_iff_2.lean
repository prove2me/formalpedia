-- Prove2me | solution 2 for QEC.Semantics.FiniteKrausFamily.mem_sameSpaceErrorSet_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:30.800848+00:00
-- url     : https://prove2.me/submissions/364fe15d-dc7d-4281-b848-12df64df63c7

import Definitions.hex_dc.hex_b1.Def_QEC_Semantics_Channels_Core
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
set_option autoImplicit false
universe u v
open QEC
open QEC.Semantics
open scoped BigOperators
noncomputable section
open QEC.Semantics.FiniteKrausFamily
variable {ι : Type v} [Fintype ι]
variable {H K : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
variable [NormedAddCommGroup K] [InnerProductSpace Complex K] [FiniteQuantumSystem K]
theorem solution (E : FiniteKrausFamily ι H H) (F : Operator H) :
    F ∈ E.sameSpaceErrorSet ↔ ∃ i : ι, E.operator i = F := by 
  exact Iff.rfl
