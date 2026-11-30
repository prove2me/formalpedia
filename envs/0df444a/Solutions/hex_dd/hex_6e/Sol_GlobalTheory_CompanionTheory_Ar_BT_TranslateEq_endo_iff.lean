-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.endo_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:14:20.177836+00:00
-- url     : https://prove2.me/submissions/f5d0bde5-b245-4789-94de-6bdb8db72536

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Theorems.hex_f5.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_exists_inducesOnPts
import Theorems.hex_bf.hex_87.Thm_GlobalTheory_CompanionTheory_IndefiniteRowSideFullHecke_TensorOrderReduction_InducesOnPts_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
theorem _root_.solution (Γ : QFGroup R T) {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {x : Spec (CommRingCat.of R) ⟶ S} {N : ℕ} {i : Γ.G.left ⟶ G.left} (hi : Γ.IsTorsionAlong G x N i)
    (A : Subalgebra R (T → R)) :
    (∀ (a : G ⟶ G) [IsMonHom a] (α : T →* T), (∀ t, (Γ.pt (α t)).left ≫ i = (Γ.pt t).left ≫ i ≫ a.left) →
      ∀ f ∈ A, (fun t => f (α t)) ∈ A) ↔
    ∀ a : G ⟶ G, IsMonHom a → ∃ aT : T →* T, InducesOnPts Γ i a aT ∧ ∀ f ∈ A, (fun t => f (aT t)) ∈ A := by
  constructor
  · intro h a ha
    obtain ⟨aT, haT⟩ := exists_inducesOnPts Γ hi a
    exact ⟨aT, haT, h a aT haT⟩
  · intro h a ha α hα
    obtain ⟨aT, haT, h'⟩ := h a ha
    rw [InducesOnPts.unique hi hα haT]
    exact h'
end GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
