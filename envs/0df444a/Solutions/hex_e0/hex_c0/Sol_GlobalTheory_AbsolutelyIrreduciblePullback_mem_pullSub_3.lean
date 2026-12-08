-- Prove2me | solution 3 for GlobalTheory.AbsolutelyIrreduciblePullback.mem_pullSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:05:03.405244+00:00
-- url     : https://prove2.me/submissions/f9ab2366-0d84-4a47-ac70-9eb7c3c0bee4

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_96.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AbsolutelyIrreduciblePullback
open Formalism.MainNotions.N
theorem solution {K L : Type} [Field K] [Field L] (f : K →+* L) {n : ℕ}
    (W : Submodule L (Fin n → L)) (v : Fin n → K) : v ∈ pullSub f W ↔ f ∘ v ∈ W := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold pullSub; first | tauto | simp_all | grind | aesop)
