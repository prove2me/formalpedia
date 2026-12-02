-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder.pt_comp_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:32:04.747471+00:00
-- url     : https://prove2.me/submissions/84700e1d-a20e-4364-b477-6b75e91ef4c2

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_ba.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEqOfHopfEmbeddingStatement
import Definitions.hex_d7.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueBtOrderEmbeddingStatement
import Definitions.hex_26.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEmbeddingOpenImmersionStatement
import Definitions.hex_7d.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderScalarExtensionStatement
import Definitions.hex_34.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderIsHopfOrderNoetherianStatement
import Definitions.hex_62.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderBaseChangeGeneric
import Theorems.hex_0b.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_BT_BaseChangeOrder_transl_apply
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7


attribute [local simp] GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder.transl_apply

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]
variable [IsDomain R] {R' : Type} [CommRing R'] [IsDomain R'] [Algebra R R']
namespace GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder
theorem _root_.solution {Γ : QFGroup R T} {Γ' : QFGroup R' T} {F : Γ'.G.left ⟶ Γ.G.left}
    (hbc : Γ'.IsBaseChange Γ (algebraMap R R') F) {A : Subalgebra R (T → R)}
    {j : Γ.G.left ⟶ Spec (CommRingCat.of A)} (hj : Γ.IsEmb A j) (t : T) :
    (Γ'.pt t).left ≫ F ≫ j = Spec.map (CommRingCat.ofHom
      ((algebraMap R' (FractionRing R')).comp ((algebraMap R R').comp
        ((Pi.evalRingHom (fun _ : T => R) t).comp A.val.toRingHom)))) := by
  obtain ⟨B, _, i, k, k', σ, hinj, h1, h2, -, h4, h5⟩ := hbc.pts
  have hρ := Spec.map_preimage (σ t ≫ j)
  set ρ := Spec.preimage (σ t ≫ j) with hρdef
  have e1 : ρ ≫ CommRingCat.ofHom k = CommRingCat.ofHom
      ((algebraMap R (FractionRing R)).comp ((Pi.evalRingHom (fun _ : T => R) t).comp A.val.toRingHom)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hρ, ← Category.assoc, h4, hj.pt]
  have e2 : ∀ a : A, ρ.hom a = i ((a : T → R) t) := by
    intro a
    apply hinj
    have := congrArg (fun g => g.hom a) e1
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at this
    rw [this, ← RingHom.comp_apply k i, h1]
    rfl
  rw [← Category.assoc, ← h5 t, Category.assoc, ← hρ, ← Spec.map_comp]
  congr 1
  ext a
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rw [e2, ← RingHom.comp_apply k' i, h2]
  rfl
end GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder
