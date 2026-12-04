-- Prove2me | solution 1 for GlobalTheory.FieldPair.Place.IsFormOrd.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:05:55.380547+00:00
-- url     : https://prove2.me/submissions/91fcf446-ead8-4dba-beea-b5e29496e889

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Theorems.hex_e6.hex_f2.Thm_GlobalTheory_FieldPair_Place_ord_mul
import Theorems.hex_91.hex_14.Thm_GlobalTheory_FieldPair_Place_ord_eq_zero
import Theorems.hex_ab.hex_1e.Thm_GlobalTheory_FieldPair_Place_toRat_ne_zero
import Theorems.hex_03.hex_74.Thm_GlobalTheory_FieldPair_Place_IsFormOrd_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_77.hex_f5.Thm_GlobalTheory_TopForm_IsFreeGen_smul_iff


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
variable {E}
namespace GlobalTheory.FieldPair.Place
namespace IsFormOrd
theorem _root_.solution {η : Forms c n} {a b : ℤ} (h : E.IsFormOrd η a)
    (h' : E.IsFormOrd η b) : a = b := by
  obtain ⟨ω, hω, f, rfl, rfl⟩ := h
  obtain ⟨ω', hω', g, e, rfl⟩ := h'
  obtain ⟨u, rfl⟩ := hω.2 ω'
  have hu := hω.smul_iff.1 hω'
  rw [map_smulₛₗ, smul_smul] at e
  have e' : (f : K) = g * u := smul_left_injective _ (E.toRat_ne_zero hω) e
  have hu0 : (u : K) ≠ 0 := (hu.map E.ring.subtype).ne_zero
  rw [e', E.ord_mul g.ne_zero hu0, E.ord_eq_zero hu, add_zero]
end IsFormOrd
end GlobalTheory.FieldPair.Place
