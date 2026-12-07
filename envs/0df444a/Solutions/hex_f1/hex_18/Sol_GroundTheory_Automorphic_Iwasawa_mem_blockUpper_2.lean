-- Prove2me | solution 2 for GroundTheory.Automorphic.Iwasawa.mem_blockUpper
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:59:56.506549+00:00
-- url     : https://prove2.me/submissions/140138d4-1eef-4bb4-a67e-2b3e9171a75e

import Mathlib
import Definitions.hex_d0.hex_7d.Def_GroundTheory_AutomorphicForms_GLnLattice
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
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
  exact Iff.rfl
