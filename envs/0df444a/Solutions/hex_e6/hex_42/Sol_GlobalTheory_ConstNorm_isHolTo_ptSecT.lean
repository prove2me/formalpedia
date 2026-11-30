-- Prove2me | solution 1 for GlobalTheory.ConstNorm.isHolTo_ptSecT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:11:41.512511+00:00
-- url     : https://prove2.me/submissions/112fd718-7322-4cf9-9fc5-9afc7388d87c

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CubeTrivialisationOnUniformisingSpace
import Definitions.hex_65.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertTrivialOfNowhereVanishing
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormGenEqConstMul
import Theorems.hex_fe.hex_4f.Thm_GlobalTheory_HolFibre_isHolTo_const
import Theorems.hex_5e.hex_1c.Thm_GlobalTheory_HolFibre_isHolTo_of_isPullback
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ConstNorm
namespace GlobalTheory.ConstNorm
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {X : Scheme.{0}} (G : Over X)
    (y : Sp ℂ ⟶ X) (e : V → (Over.mk y ⟶ G)) (he : IsHolTo Set.univ fun z => (e z).left) :
    IsHolTo Set.univ fun z => (Out.ptSecT G (e z)).left := by
  have h1 : ∀ z, (Out.ptSecT G (e z)).left ≫ (fst (Over.mk y) G).left = 𝟙 _ := fun z => by
    rw [← Over.comp_left, Out.ptSecT, lift_fst, Over.id_left]
  have h2 : ∀ z, (Out.ptSecT G (e z)).left ≫ (snd (Over.mk y) G).left = (e z).left := fun z => by
    rw [← Over.comp_left, Out.ptSecT, lift_snd]
  refine HolFibre.isHolTo_of_isPullback (Z := (Over.mk y ⊗ G).left) (p := (fst (Over.mk y) G).left)
    (q := (snd (Over.mk y) G).left) (s := (Over.mk y).hom) (t := G.hom)
    (IsPullback.of_hasPullback (Over.mk y).hom G.hom) ?_ ?_
  · exact (funext h1).symm ▸ HolFibre.isHolTo_const isOpen_univ _
  · exact (funext h2).symm ▸ he
end GlobalTheory.ConstNorm
