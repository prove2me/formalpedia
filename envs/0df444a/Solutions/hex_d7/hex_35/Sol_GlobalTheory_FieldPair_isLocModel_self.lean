-- Prove2me | solution 1 for GlobalTheory.FieldPair.isLocModel_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:09:19.110786+00:00
-- url     : https://prove2.me/submissions/5bb06097-2fa5-4529-92d0-f8cba20cc36b

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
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
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair
variable {k K : Type} [Field k] [Field K]
attribute [instance] Place.dvr
namespace GlobalTheory.FieldPair
theorem _root_.solution : IsLocModel (RingHom.id k) ⊤ where
  const_mem _ := trivial
  isLocalRing := (Subring.topEquiv (R := k)).symm.isLocalRing
  essFiniteType := (RingHom.FiniteType.of_surjective _ fun a => ⟨a.1, rfl⟩).essFiniteType
  frac f := ⟨f, trivial, 1, trivial, one_ne_zero, mul_one f⟩
end GlobalTheory.FieldPair
