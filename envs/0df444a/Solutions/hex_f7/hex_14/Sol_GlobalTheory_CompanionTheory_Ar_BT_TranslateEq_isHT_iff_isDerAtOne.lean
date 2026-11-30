-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.isHT_iff_isDerAtOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:17:31.410013+00:00
-- url     : https://prove2.me/submissions/afd94507-a598-43d7-aeab-20defb13c647

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Theorems.hex_fa.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_valAt_add_one
import Theorems.hex_ea.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_valAt_sub_one
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
variable (Γ : QFGroup R T) {S : Scheme.{0}} {G : Over S} [GrpObj G] {x : Spec (CommRingCat.of R) ⟶ S}
  (i : Γ.G.left ⟶ G.left) {L : Type} [AddCommGroup L] [Module R L] (M : LieModel G x L) (N : ℕ)
namespace GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
theorem _root_.solution (χ : T →* Rˣ) (w : Module.Dual R L) :
    Γ.IsHT i M N χ w ↔ Γ.IsDerAtOne i M N (fun t => ((χ t : Rˣ) : R) - 1) w := by
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s - 1, fun t => ?_, fun e => ?_⟩
    · rw [valAt_sub_one, hs t, map_sub, map_one]
    · obtain ⟨v, h₁, h₂, h₃⟩ := h e
      refine ⟨v, h₁, h₂, ?_⟩
      rw [valAt_sub_one, h₃]
      simp
  · rintro ⟨s, hs, h⟩
    refine ⟨s + 1, fun t => ?_, fun e => ?_⟩
    · rw [valAt_add_one, hs t]
      simp
    · obtain ⟨v, h₁, h₂, h₃⟩ := h e
      refine ⟨v, h₁, h₂, ?_⟩
      rw [valAt_add_one, h₃]
      simp [add_comm]
end GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
