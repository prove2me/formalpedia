-- Prove2me | solution 3 for GroundTheory.Automorphic.Iwasawa.mem_blockUpper
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:43:30.366427+00:00
-- url     : https://prove2.me/submissions/a9243146-e5f9-4617-a34a-36140853fc61

import Mathlib
import Definitions.hex_d0.hex_7d.Def_GroundTheory_AutomorphicForms_GLnLattice
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open ValuativeRel Matrix Filter
open scoped Pointwise
open GroundTheory.Automorphic.Iwasawa
open GLnLocal
variable (F : Type*) [Field F] (n : ℕ)
theorem solution {α : Type*} [LinearOrder α] {β : Fin n → α} {g : GL (Fin n) F} :
    g ∈ blockUpper F n β ↔ (g : Matrix (Fin n) (Fin n) F).BlockTriangular β := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
