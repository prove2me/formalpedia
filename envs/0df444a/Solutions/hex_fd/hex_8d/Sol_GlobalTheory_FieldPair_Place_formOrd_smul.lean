-- Prove2me | solution 1 for GlobalTheory.FieldPair.Place.formOrd_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:19:51.462541+00:00
-- url     : https://prove2.me/submissions/3ee7cb68-6a2e-49ff-8a9c-3c09fa989d6d

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Theorems.hex_e6.hex_f2.Thm_GlobalTheory_FieldPair_Place_ord_mul
import Theorems.hex_03.hex_74.Thm_GlobalTheory_FieldPair_Place_IsFormOrd_ne_zero
import Theorems.hex_c9.hex_cd.Thm_GlobalTheory_FieldPair_Place_formOrd_smul_toRat
import Theorems.hex_b3.hex_f3.Thm_GlobalTheory_FieldPair_Place_isFormOrd_formOrd
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair
variable {k K : Type} [Field k] [Field K]
attribute [instance] Place.dvr
open GlobalTheory.FieldPair.Place
variable {c : k →+* K} (E : Place c) {n : ℕ}
namespace GlobalTheory.FieldPair.Place
theorem _root_.solution [PerfectField k] {x : Fin n → K} (hx : TrBasis c x) {η : Forms c n}
    (hη : η ≠ 0) {f : K} (hf : f ≠ 0) : E.formOrd (f • η) = E.ord f + E.formOrd η := by
  obtain ⟨ω, hω, g, e, h⟩ := E.isFormOrd_formOrd hx hη
  rw [← h, e, smul_smul, E.formOrd_smul_toRat hω (mul_ne_zero hf g.ne_zero),
    E.ord_mul hf g.ne_zero]
end GlobalTheory.FieldPair.Place
