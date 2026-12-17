-- Prove2me | solution 1 for GlobalTheory.ShFam.ParamTwo.arTop_lift2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:44:58.935661+00:00
-- url     : https://prove2.me/submissions/c930f930-0940-4215-9800-78903a0f25e1

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwo
import Theorems.hex_ff.hex_99.Thm_GlobalTheory_ShFam_ParamTwo_parOf_of_hasPar
import Theorems.hex_b0.hex_b4.Thm_GlobalTheory_ShFam_ParamTwo_hasPar_lift2
import Theorems.hex_c7.hex_05.Thm_GlobalTheory_ShFam_ParamTwo_lift_two_ne_zero
import Theorems.hex_fa.hex_16.Thm_GlobalTheory_ShFam_ParamTwo_adlOf_lift2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.BasicNotions.DV
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.ParamTwo
open GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)
namespace GlobalTheory.ShFam.ParamTwo
theorem _root_.solution {C : CxSt F} (hm : Mets Y C) {R : ℝ} (hR : hm (some (max R 2)) = hm (some R))
    {w : Sym E →₀ ℤ} (h : HasPar R w) : (adlOf Y hm (w.mapDomain lift2)).arTop = (adlOf Y hm w).arTop := by
  by_cases hw : w = 0
  · subst hw; rw [Finsupp.mapDomain_zero]
  · rw [adlOf_lift2 Y hm w (by rw [parOf_of_hasPar h hw, parOf_of_hasPar (hasPar_lift2 h) (lift_two_ne_zero h hw), hR])]
end GlobalTheory.ShFam.ParamTwo
