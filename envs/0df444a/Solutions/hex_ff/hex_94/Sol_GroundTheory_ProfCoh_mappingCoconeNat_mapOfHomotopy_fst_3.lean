-- Prove2me | solution 3 for GroundTheory.ProfCoh.mappingCoconeNat.mapOfHomotopy_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:02.715296+00:00
-- url     : https://prove2.me/submissions/a8126938-4043-43f6-b6d9-ce0739ce741b

import Mathlib
import Definitions.hex_d9.hex_f1.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeMap
import Definitions.hex_bb.hex_d8.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConeHomotopy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.mappingCoconeNat
variable {K L K' L' : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L} {f' : K' ⟶ L'}
  {α : K ⟶ K'} {β : L ⟶ L'}
theorem solution (h : Homotopy (f ≫ β) (α ≫ f')) :
    mapOfHomotopy h ≫ fst f' = fst f ≫ α := by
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
  | (try unfold mapOfHomotopy; try unfold fst; first | rfl | simp_all | ring | omega | grind | aesop)
