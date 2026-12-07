-- Prove2me | solution 2 for PI.InvTopW.natCast_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:40:48.106753+00:00
-- url     : https://prove2.me/submissions/45a0717e-4647-469d-813b-91dbd35de378

import Mathlib
import Definitions.hex_6c.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_EntriesLat
import Definitions.hex_b2.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_FiniteNeighbourhoodSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.InvTopW
open NumberField IsDedekindDomain Topology Filter
theorem solution (F : Type) [Field F] [NumberField F] (N : ℕ)
    (z : FiniteAdeleRing (𝓞 F) F) (v : HeightOneSpectrum (𝓞 F)) :
    ((N : FiniteAdeleRing (𝓞 F) F) * z) v = (N : v.adicCompletion F) * z v := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
