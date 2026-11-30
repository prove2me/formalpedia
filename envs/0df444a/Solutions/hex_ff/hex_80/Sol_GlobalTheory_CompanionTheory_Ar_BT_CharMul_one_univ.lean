-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.CharMul.one_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:53:16.653132+00:00
-- url     : https://prove2.me/submissions/c82d737f-5a85-45a3-963c-8d7d3409546e

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Theorems.hex_c9.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharMul_pull
import Theorems.hex_1d.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharMul_appTop_pt
import Theorems.hex_e0.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharMul_appTop_gen_injective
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.CharMul
variable {R : Type} [CommRing R] [IsDomain R]
variable {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.BT.CharMul
theorem _root_.solution (Γ : QFGroup R T) (χ : T →* Rˣ) (s : Γ(Γ.G.left, ⊤))
    (hs : Γ.HasValues s (fun t => ((χ t : Rˣ) : R))) :
    (η[Γ.G]).left.appTop s = 1 := by
  let g : genPt R ⟶ 𝟙_ (Over (Spec (CommRingCat.of R))) := toUnit _
  have hg : g.left = Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) := by
    have := Over.w g
    simpa using this
  have h1 : g.left.appTop ((η[Γ.G]).left.appTop s) = 1 := by
    rw [pull]
    have : g ≫ η[Γ.G] = Γ.pt 1 := by
      rw [map_one, Hom.one_def]
    rw [this, appTop_pt Γ s _ hs, map_one χ, Units.val_one, map_one, map_one]
  have inj : Function.Injective (g.left.appTop) := by
    rw [hg]
    exact appTop_gen_injective
  exact inj (h1.trans (map_one _).symm)
end GlobalTheory.CompanionTheory.Ar.BT.CharMul
