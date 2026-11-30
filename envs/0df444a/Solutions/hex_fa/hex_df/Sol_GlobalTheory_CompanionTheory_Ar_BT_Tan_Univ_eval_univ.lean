-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ.eval_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:59:04.499745+00:00
-- url     : https://prove2.me/submissions/2c4a1afe-c4e0-4b52-bf40-ebd5a37d90f1

import Mathlib
import Definitions.hex_2f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerRingInjective
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_59.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualLatticePointUniversal
import Theorems.hex_8f.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_pt_sum
import Theorems.hex_77.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_hom_scalar_pt
import Theorems.hex_b5.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_hom_univ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Tan GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.LieEx GlobalTheory.CompanionTheory.Ar.BT.Tan
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {R : Type} [CommRing R]
  {x : Spec (CommRingCat.of R) ⟶ S} {L : Type} [AddCommGroup L] [Module R L]
variable {J : Type} [Fintype J]
variable {V : Type} [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
namespace GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
theorem _root_.solution (M : LieModel G x L) {e : J → L} {w : J → Module.Dual R L}
    (he : ∀ y, ∑ k, w k y • e k = y) (y : L) :
    hom x (Module.Dual.eval R L y) ≫ univ M e w = M.pt y := by
  rw [hom_univ]
  conv_rhs => rw [← he y, pt_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  exact hom_scalar_pt M _ _
end GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
