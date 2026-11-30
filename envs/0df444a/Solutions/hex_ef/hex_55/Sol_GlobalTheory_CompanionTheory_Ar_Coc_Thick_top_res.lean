-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.Thick.top_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:22:39.006622+00:00
-- url     : https://prove2.me/submissions/6ea1fd0e-f3fd-4642-ba50-8ca524bfcd3f

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_15.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUnique
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.Thick
namespace GlobalTheory.CompanionTheory.Ar.Coc.Thick
theorem _root_.solution {Y : Scheme.{0}} (V : Y.Opens) (s : Γ(Y, ⊤)) :
    V.topIso.hom.hom (V.ι.appTop.hom s) = (Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom s := by
  have h : V.ι.appTop ≫ V.topIso.hom = Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op :=
    (Y.presheaf.map_comp (homOfLE (x := V.ι ''ᵁ ⊤) le_top).op (eqToHom V.ι_image_top.symm).op).symm.trans
      (congrArg _ (Subsingleton.elim _ _))
  exact congrArg (fun q => q.hom s) h
end GlobalTheory.CompanionTheory.Ar.Coc.Thick
