-- Prove2me | solution 3 for GroundTheory.ProfCoh.charHom_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:55:17.060474+00:00
-- url     : https://prove2.me/submissions/7dfa41b0-a7f2-4784-afad-c0c78589219b

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_6e.hex_a4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_CupPairingEvalPairingCohomologyMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {k Γ : Type u} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
variable {n : ℕ}
omit [TopologicalSpace Γ] [IsTopologicalGroup Γ]
theorem solution (W : Subgroup Γ) (M : Rep.{u} (ULift.{u} ℤ) Γ)
    (hW : ∀ w ∈ W, ∀ m : M, M.ρ w m = m) (χ : M →+ ZMod n) (m : M) :
    (charHom W M hW χ).hom m = (ULift.up (χ m) : zmodRep.{u} W n) := by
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
  | (try unfold zmodRep; first | rfl | simp_all | ring | omega | grind | aesop)
