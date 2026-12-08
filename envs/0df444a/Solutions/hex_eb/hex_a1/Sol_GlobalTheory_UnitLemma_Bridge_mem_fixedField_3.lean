-- Prove2me | solution 3 for GlobalTheory.UnitLemma.Bridge.mem_fixedField
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:30:28.865044+00:00
-- url     : https://prove2.me/submissions/8dd08da4-1be1-4635-917e-e69bc7e3b8be

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_12.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocallyCompactOfComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Bridge
theorem solution {E : Type} [Field E] (c : E ≃+* E) (x : E) : x ∈ fixedField c ↔ c x = x := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold fixedField; first | tauto | simp_all | grind | aesop)
