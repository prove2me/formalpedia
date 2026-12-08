-- Prove2me | solution 2 for ReciprocityTheory.Coh.CompatibleChartOperations.mk_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:58:19.853414+00:00
-- url     : https://prove2.me/submissions/d9192810-2d56-4748-ad97-84c476dab901

import Definitions.hex_51.hex_c2.Def_ReciprocityTheory_GroupCohomology_CupConnRightStatement
import Definitions.hex_b7.hex_9e.Def_ReciprocityTheory_GroupCohomology_ProdHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
open Cx Function
universe u
open ReciprocityTheory.Coh.CompatibleChartOperations
variable {R : Type u} [CommRing R]
theorem solution {A : Cx R} {n : ℕ} (x : A.Z n) :
    (Submodule.Quotient.mk x : A.H n) = 0 ↔ x.1 ∈ A.B n := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold A.H; try unfold A.B; first | tauto | simp_all | grind | aesop)
