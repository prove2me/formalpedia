-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.exists_bichar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:56:21.012927+00:00
-- url     : https://prove2.me/submissions/fcee2138-9836-4a26-a551-8d3d3c81b404

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_81.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExtTensor
import Definitions.hex_25.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcTors
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_1b.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegular
import Definitions.hex_6a.hex_20.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValAtSpecMap
import Theorems.hex_01.hex_c1.Thm_PositivityTheory_Xgn_TestGroupPoint_liftSurj_apply
import Theorems.hex_3a.hex_ce.Thm_PositivityTheory_Xgn_TestGroupPoint_qhom_surj
import Theorems.hex_7a.hex_23.Thm_PositivityTheory_Xgn_TestGroupPoint_qhom_eq_one
import Theorems.hex_5f.hex_cd.Thm_PositivityTheory_Xgn_TestGroupPoint_pow_val_add
import Theorems.hex_b0.hex_8b.Thm_PositivityTheory_Xgn_TestGroupPoint_pow_val_nsmul
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.Num.FamEx
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution {E : Type} [Field E] [NumberField E] (N p n : ℕ) [NeZero n] (hn : p ∣ n) {U : Type} [CommGroup U]
    (ζ : U) (hζ : ζ ^ p = 1) (e : (Fin N → 𝓞 E) →+ (Fin N → 𝓞 E) →+ ZMod n) :
    ∃ β : TorsT E N p →* TorsT E N p →* U, ∀ x x', β (qmk p x) (qmk p x') = ζ ^ (e x x').val := by
  have hζn : ζ ^ n = 1 := by
    obtain ⟨k, hk⟩ := hn
    rw [hk, pow_mul, hζ, one_pow]
  have kk : ∀ a : ZMod n, ζ ^ (p • a).val = 1 := fun a => by
    rw [pow_val_nsmul hζn, hζ, one_pow]
  let inner : (Fin N → 𝓞 E) → (Multiplicative (Fin N → 𝓞 E) →* U) := fun x =>
    { toFun := fun x' => ζ ^ (e x (Multiplicative.toAdd x')).val
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [toAdd_mul, map_add]
        exact pow_val_add hζn _ _ }
  have hin : ∀ x z, qhom N p z = 1 → inner x z = 1 := fun x z hz => by
    obtain ⟨y', hy'⟩ := (qhom_eq_one N p (Multiplicative.toAdd z)).1 hz
    show ζ ^ (e x (Multiplicative.toAdd z)).val = 1
    rw [hy', map_nsmul]
    exact kk _
  let g : (Fin N → 𝓞 E) → (TorsT E N p →* U) := fun x =>
    liftSurj (qhom N p) (qhom_surj N p) (inner x) (hin x)
  have hg : ∀ x (z : Multiplicative (Fin N → 𝓞 E)),
      g x (qhom N p z) = ζ ^ (e x (Multiplicative.toAdd z)).val := fun x z =>
    liftSurj_apply _ _ _ _ z
  let outer : Multiplicative (Fin N → 𝓞 E) →* (TorsT E N p →* U) :=
    { toFun := fun x => g (Multiplicative.toAdd x)
      map_one' := by
        refine MonoidHom.ext fun t => ?_
        obtain ⟨z, rfl⟩ := qhom_surj N p t
        rw [MonoidHom.one_apply, hg]
        simp
      map_mul' := fun a b => by
        refine MonoidHom.ext fun t => ?_
        obtain ⟨z, rfl⟩ := qhom_surj N p t
        rw [MonoidHom.mul_apply, hg, hg, hg, toAdd_mul, map_add, AddMonoidHom.add_apply]
        exact pow_val_add hζn _ _ }
  refine ⟨liftSurj (qhom N p) (qhom_surj N p) outer ?_, fun x x' => ?_⟩
  · intro z hz
    obtain ⟨y', hy'⟩ := (qhom_eq_one N p (Multiplicative.toAdd z)).1 hz
    refine MonoidHom.ext fun t => ?_
    obtain ⟨w, rfl⟩ := qhom_surj N p t
    show g (Multiplicative.toAdd z) (qhom N p w) = 1
    rw [hg, hy', map_nsmul]
    exact kk _
  · show liftSurj _ _ outer _ (qhom N p (Multiplicative.ofAdd x)) (qhom N p (Multiplicative.ofAdd x')) = _
    rw [liftSurj_apply]
    show g x (qhom N p (Multiplicative.ofAdd x')) = _
    rw [hg]
    rfl
end PositivityTheory.Xgn.TestGroupPoint
