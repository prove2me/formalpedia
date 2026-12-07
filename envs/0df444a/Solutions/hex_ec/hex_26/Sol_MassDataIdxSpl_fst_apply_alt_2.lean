-- Prove2me | solution 2 for MassDataIdxSpl.fst_apply_alt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:46.318328+00:00
-- url     : https://prove2.me/submissions/0bb22d4d-f828-438a-a7a1-d373dc66962e

import Mathlib
import Definitions.hex_98.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FstMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSpl
variable {K T : Type} [Field K] [CommRing T] [Algebra K T] (θ : T ≃ₐ[K] K × K) {n : Type}
theorem solution (v : n → T) (i : n) : pr1 θ v i = (θ (v i)).1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
