-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.ev_homotopy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:37:29.94316+00:00
-- url     : https://prove2.me/submissions/75ff7bdb-ab09-4476-b9f7-176339c98a21

import Mathlib
import Definitions.hex_b3.hex_44.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ConsCompSuccAboveZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory Opposite TopologicalSpace
universe w u v
variable {X : TopCat.{u}} {ι : Type w}
variable (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) (U : ι → Opens X)
variable (A : X → AddCommGrpCat.{u})
theorem solution {n : ℕ} (σ : Cochain (discPresheaf A) U (n + 1)) (j : Fin (n + 1) → ι)
    (x : X) (hx : x ∈ inter U j) :
    ev A x hx (homotopy U A σ j) = ev A x (mem_inter_cons U j hx)
      (σ (Fin.cons (chosenIdx U x (exists_mem_of_mem_inter U j hx)) j)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
