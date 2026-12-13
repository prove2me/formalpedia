-- Prove2me | solution 2 for GroundTheory.GroupCoh.coe_transferInv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:19.042366+00:00
-- url     : https://prove2.me/submissions/a69adf37-3e77-415c-a50d-bd7b13248a36

import Mathlib
import Definitions.hex_49.hex_55.Def_GroundTheory_TateCohomology_CoresRes
import Definitions.hex_7d.hex_e4.Def_GroundTheory_TateCohomology_TateZeroClass
import Definitions.hex_6e.hex_f9.Def_GroundTheory_TateCohomology_ResCoresZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits Rep groupCohomology
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (S : Subgroup G) {A : Rep.{u} k G}
variable [Fintype G]
theorem solution (y : (res S.subtype A).ρ.invariants) :
    (transferInv S y : A) = transferSum S y := by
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
  | (try unfold transferSum; first | rfl | simp_all | ring | omega | grind | aesop)
