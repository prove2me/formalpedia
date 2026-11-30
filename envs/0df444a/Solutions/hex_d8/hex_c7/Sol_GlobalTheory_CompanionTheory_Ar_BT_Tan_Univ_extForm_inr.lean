-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ.extForm_inr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:00:45.304131+00:00
-- url     : https://prove2.me/submissions/2e6f3c99-e20c-4913-b4e5-4a172ea9bba1

import Mathlib
import Definitions.hex_2f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerRingInjective
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_59.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualLatticePointUniversal
import Theorems.hex_ee.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_dual_expand
import Theorems.hex_fd.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_extForm_sum
import Theorems.hex_da.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_inr_sum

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
variable {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
  {L L' : Type} [AddCommGroup L] [Module R L]
  [AddCommGroup L'] [Module (TrivSqZeroExt R V) L'] [Module R L'] [IsScalarTower R (TrivSqZeroExt R V) L']
  {β : L →ₗ[R] L'} {J : Type} [Fintype J] {e : J → L} {w : J → Module.Dual R L}
namespace GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
theorem _root_.solution (hβ : IsBaseChange (TrivSqZeroExt R V) β) (he : ∀ y, ∑ k, w k y • e k = y)
    (φ : Module.Dual R L →ₗ[R] V) (f : Module.Dual R L) :
    extForm hβ f (∑ k, (TrivSqZeroExt.inr (φ (w k)) : TrivSqZeroExt R V) • β (e k)) =
      TrivSqZeroExt.inr (φ f) := by
  rw [extForm_sum]
  conv_rhs => rw [← dual_expand he f]
  rw [map_sum, inr_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, TrivSqZeroExt.inr_smul, Algebra.smul_def, mul_comm]
end GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
