-- Prove2me | solution 2 for PI.IsoDetW.Loc.mem_cI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:31.206556+00:00
-- url     : https://prove2.me/submissions/d4fe9893-96a2-4e1b-ae5d-e7b193464d50

import Mathlib
import Definitions.hex_03.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_LidxAntisymm
import Definitions.hex_4a.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_AlgebraMapMemCI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IsoDetW PI.IsoDetW.Loc
open PI.IsoDetDefs IsDedekindDomain
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
theorem solution {J : Ideal R} {x : K} : x ∈ cI K J ↔ ∃ y ∈ J, algebraMap R K y = x := by 
  exact Iff.rfl
