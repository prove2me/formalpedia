-- Prove2me | solution 1 for GlobalTheory.Adopt.metWeight_isConj_of_conj_norms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:21:28.427747+00:00
-- url     : https://prove2.me/submissions/6a2c1551-6616-428e-b4ab-fc10fd97e024

import Mathlib
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_84.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjPointNormPowEq
import Definitions.hex_b1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetWeightIsConjOfConjNorms
import Theorems.hex_55.hex_e5.Thm_MetricConjugation_GlobalTheory_CompanionTheory_MetConj_metWeight_isConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CxPts GlobalTheory.Mean4O.CombForm
namespace _root_.GlobalTheory.Adopt
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (Δ : Y.Dv) (m : ∀ σ, C.Met Y σ Δ) (hm : ∀ σ y, PosAt (m σ) y), (∀ (σ σ' : F →+* ℂ) (y : Pts Y σ) (y' : Pts Y σ'), y'.1 = spMap (starRingEnd ℂ) ≫ y.1 → C.pn Y σ' Δ (m σ') (C.cx Y σ' (genAt Δ (under y'))) y' = C.pn Y σ Δ (m σ) (C.cx Y σ (genAt Δ (under y))) y) → ∀ σ σ', (metWeight Δ (m σ) (hm σ)).IsConj (metWeight Δ (m σ') (hm σ')) := by
  first | exact @MetricConjugation.GlobalTheory.CompanionTheory.MetConj.metWeight_isConj | exact MetricConjugation.GlobalTheory.CompanionTheory.MetConj.metWeight_isConj | (intros; apply MetricConjugation.GlobalTheory.CompanionTheory.MetConj.metWeight_isConj <;> assumption)
end _root_.GlobalTheory.Adopt
