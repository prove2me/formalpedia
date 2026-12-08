-- Prove2me | solution 3 for MassDataIdxSpl.fst_apply_alt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:12:52.49848+00:00
-- url     : https://prove2.me/submissions/16168b0a-040f-430b-a64a-5c304eab219e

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold pr1; first | rfl | simp_all | ring | omega | grind | aesop)
