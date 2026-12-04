-- Prove2me | solution 1 for GlobalTheory.FlagZ.evalGL_map_univGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:29:56.094318+00:00
-- url     : https://prove2.me/submissions/3f7281e7-341c-46d0-9511-6e883251cd84

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_SheafLES_map_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
open GlobalTheory GlobalTheory.FlagZ
variable (ι : Type) [Fintype ι] (N : ℕ) {A B : Type} [CommRing A] [CommRing B]
variable {ι N}
namespace GlobalTheory.FlagZ
theorem _root_.solution (ψ : GLRing ι N →+* A) :
    evalGL (fun τ => GeneralLinearGroup.map ψ (univGL ι N τ)) = ψ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (genDet ι N)) (MvPolynomial.ringHom_ext'
    (RingHom.ext_int _ _) fun x => ?_)
  rw [RingHom.comp_apply, RingHom.comp_apply, evalGL_X, GeneralLinearGroup.map_apply, univGL_apply]
end GlobalTheory.FlagZ
