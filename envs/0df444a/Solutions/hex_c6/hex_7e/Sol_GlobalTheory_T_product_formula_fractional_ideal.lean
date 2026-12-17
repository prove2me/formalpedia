-- Prove2me | solution 1 for GlobalTheory.T.product_formula_fractional_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:07:40.318578+00:00
-- url     : https://prove2.me/submissions/de20bad9-37c2-4094-b571-31d651a788b7

import Mathlib
import Definitions.hex_d7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaFractionalIdeal
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_4f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaFractionalIdealStatement
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_LieSmooth_finsum_sum_log_iSup_eq_idealLog
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] (φ : F →+* K) (𝔞 : Submodule (𝓞 K) K), 𝔞.FG → 𝔞 ≠ ⊥ → (Function.support fun v : HeightOneSpectrum (𝓞 F) => ∑ θ : EmbOver φ, Real.log (⨆ a : 𝔞, (extOf v).w (θ.1 a))).Finite ∧ ∑ᶠ v : HeightOneSpectrum (𝓞 F), ∑ θ : EmbOver φ, Real.log (⨆ a : 𝔞, (extOf v).w (θ.1 a)) = idealLog 𝔞 := by
  first | exact @GlobalTheory.LieSmooth.finsum_sum_log_iSup_eq_idealLog | exact GlobalTheory.LieSmooth.finsum_sum_log_iSup_eq_idealLog | (intros; apply GlobalTheory.LieSmooth.finsum_sum_log_iSup_eq_idealLog <;> assumption)
end _root_.GlobalTheory.T
