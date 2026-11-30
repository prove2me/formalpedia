-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ.expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:48:14.78844+00:00
-- url     : https://prove2.me/submissions/5a75db2b-b393-4fe2-901b-7d78f519df8d

import Mathlib
import Definitions.hex_2f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerRingInjective
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_59.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualLatticePointUniversal
import Theorems.hex_15.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_extForm_apply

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
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {L L' : Type} [AddCommGroup L] [Module R L]
  [AddCommGroup L'] [Module B L'] [Module R L'] [IsScalarTower R B L'] {β : L →ₗ[R] L'}
  {J : Type} [Fintype J] {e : J → L} {w : J → Module.Dual R L}
namespace GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
theorem _root_.solution (hβ : IsBaseChange B β) (he : ∀ y, ∑ k, w k y • e k = y) (l : L') :
    l = ∑ k, extForm hβ (w k) l • β (e k) := by
  refine hβ.inductionOn l (fun l => l = ∑ k, extForm hβ (w k) l • β (e k)) ?_ ?_ ?_ ?_
  · simp
  · intro y
    simp only [extForm_apply, algebraMap_smul]
    conv_lhs => rw [← he y]
    simp only [map_sum, map_smul]
  · intro s n h
    simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    rw [← h]
  · intro a b ha hb
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [← ha, ← hb]
end GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
