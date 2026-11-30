-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TanLift.tangent_mod_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:47:58.843135+00:00
-- url     : https://prove2.me/submissions/bb853184-9ae3-4800-927d-1ee5550a097e

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_ef.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumber
import Theorems.hex_f9.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_BT_TanLift_comp_one_over
import Theorems.hex_c7.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_BT_TanLift_comp_pow_over
import Theorems.hex_99.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_BT_TanLift_pt_nsmul
import Theorems.hex_2d.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_BT_TanLift_dualMap_epsMul
import Theorems.hex_d3.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_BT_TanLift_dualMap_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TanLift
namespace GlobalTheory.CompanionTheory.Ar.BT.TanLift
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G] (x : Spec (CommRingCat.of R) ⟶ S) (N : ℕ) (i : Γ.G.left ⟶ G.left), Γ.IsTorsionAlong G x N i → ∀ (L : Type) [AddCommGroup L] [Module R L] (M : LieModel G x L) (e : L), ∃! (v : Spec (CommRingCat.of (DualNumber (R ⧸ Ideal.span {(N : R)}))) ⟶ Γ.G.left), v ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom ((algebraMap (R ⧸ Ideal.span {(N : R)}) (DualNumber (R ⧸ Ideal.span {(N : R)}))).comp (Ideal.Quotient.mk _))) ∧ v ≫ i = Spec.map (CommRingCat.ofHom (dualMap (Ideal.Quotient.mk (Ideal.span {(N : R)})))) ≫ (M.pt e).left := by
  intro R _ _ T _ _ Γ S G _ _ x N i hi L _ _ M e
  obtain ⟨-, -, hinj, htors⟩ := hi
  let Y : Over (Spec (CommRingCat.of R)) := Over.mk (Spec.map (CommRingCat.ofHom
    ((algebraMap (R ⧸ Ideal.span {(N : R)}) (DualNumber (R ⧸ Ideal.span {(N : R)}))).comp
      (Ideal.Quotient.mk (Ideal.span {(N : R)})))))
  have hu : Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.dualMap (Ideal.Quotient.mk (Ideal.span {(N : R)})))) ≫
      (GlobalTheory.CompanionTheory.Ar.epsAt x).hom = (Over.mk (Y.hom ≫ x)).hom := by
    simp only [GlobalTheory.CompanionTheory.Ar.epsAt, Over.mk_hom, Y]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, GlobalTheory.CompanionTheory.Ar.BT.TanLift.dualMap_algebraMap]
  let u : Over.mk (Y.hom ≫ x) ⟶ GlobalTheory.CompanionTheory.Ar.epsAt x := Over.homMk _ hu
  let u₀ : Over.mk (Y.hom ≫ x) ⟶ Over.mk x := Over.homMk Y.hom rfl
  have hN : Ideal.Quotient.mk (Ideal.span {(N : R)}) (N : R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have htan : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫ (M.pt e).left =
      (1 : Over.mk x ⟶ G).left := M.2 e
  have hg : (u ≫ M.pt e) ^ N = 1 := by
    rw [← GlobalTheory.CompanionTheory.Ar.BT.TanLift.comp_pow_over, ← GlobalTheory.CompanionTheory.Ar.BT.TanLift.pt_nsmul, ← Nat.cast_smul_eq_nsmul R,
      ← GlobalTheory.CompanionTheory.Ar.BT.TanLift.comp_one_over u₀]
    apply Over.OverMorphism.ext
    have e₁ : (u ≫ M.pt ((N : R) • e)).left =
        Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.dualMap (Ideal.Quotient.mk (Ideal.span {(N : R)})))) ≫
          Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.epsMul (N : R))) ≫ (M.pt e).left := by
      rw [Over.comp_left, M.6]
      rfl
    have e₂ : (u₀ ≫ (1 : Over.mk x ⟶ G)).left =
        Spec.map (CommRingCat.ofHom
          ((algebraMap (R ⧸ Ideal.span {(N : R)}) (DualNumber (R ⧸ Ideal.span {(N : R)}))).comp
            (Ideal.Quotient.mk (Ideal.span {(N : R)})))) ≫
          Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫ (M.pt e).left := by
      rw [Over.comp_left, htan]
      rfl
    rw [e₁, e₂, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, GlobalTheory.CompanionTheory.Ar.BT.TanLift.dualMap_epsMul _ _ hN]
  obtain ⟨y, hy⟩ := (htors Y (u ≫ M.pt e)).1 hg
  refine ⟨y.left, ⟨Over.w y, ?_⟩, ?_⟩
  · rw [hy]
    rfl
  · rintro v ⟨hv₁, hv₂⟩
    have hv : Over.homMk (U := Y) (V := Γ.G) v hv₁ = y := by
      refine hinj Y _ y ?_
      change v ≫ i = _
      rw [hv₂, hy]
      rfl
    calc v = (Over.homMk (U := Y) (V := Γ.G) v hv₁).left := rfl
      _ = y.left := by rw [hv]
end GlobalTheory.CompanionTheory.Ar.BT.TanLift
