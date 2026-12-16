-- Prove2me | solution 1 for GlobalTheory.T.good_reduction_model_everywhere
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:32:03.512553+00:00
-- url     : https://prove2.me/submissions/8fcefcc7-1cd2-4fe5-8ab1-2847daf186fd

import Mathlib
import Definitions.hex_e9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionModelEverywhere
import Mathlib
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Definitions.hex_f6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionModelEverywhereStatement
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_6a.hex_ae.Thm_GlobalTheory_FlatDegreeCompare_hasModel_of_goodAt
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (c : Coeff l) (k : Type) [Field k] [NumberField k] (j : c.F →+* k) (o : Obj D l (baseKA l) (spMap j ≫ spMap (IntermediateField.inclusion c.le).toRingHom)), 1 ≤ D.p + D.q → (∀ p : ℕ, p.Prime → l.GoodAt p) → l.A = 1 → ∀ 𝔭 : HeightOneSpectrum (𝓞 k), HasModel o.t 𝔭 := by
  first | exact @GlobalTheory.FlatDegreeCompare.hasModel_of_goodAt | exact GlobalTheory.FlatDegreeCompare.hasModel_of_goodAt | (intros; apply GlobalTheory.FlatDegreeCompare.hasModel_of_goodAt <;> assumption)
end _root_.GlobalTheory.T
