-- Prove2me | solution 2 for GroundTheory.ProfCoh.kummerCorrespondence_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:32:01.950255+00:00
-- url     : https://prove2.me/submissions/ea4fa33c-43e5-4fa8-93c0-b69fe0d42219

import Mathlib
import Definitions.hex_c9.hex_94.Def_GroundTheory_ProfiniteCohomology_KummerBasic
import Definitions.hex_8d.hex_96.Def_GroundTheory_ProfiniteCohomology_KummerFinite
import Definitions.hex_61.hex_fe.Def_GroundTheory_ProfiniteCohomology_KummerCorrespondence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.ProfCoh
open Polynomial IntermediateField
variable (K : Type*) [Field K] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
variable (Ω : Type*) [Field Ω] [Algebra K Ω]
theorem solution [IsSepClosed Ω]
    (E : {E : IntermediateField K Ω //
      IsGalois K E ∧ IsMulCommutative Gal(E/K) ∧ Monoid.exponent Gal(E/K) ∣ n}) :
    (kummerCorrespondence K n Ω).symm E = kummerGroup K n E.1 := by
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
  | (try unfold kummerCorrespondence; try unfold symm; try unfold kummerGroup; first | rfl | simp_all | ring | omega | grind | aesop)
