-- Prove2me | solution 1 for GlobalTheory.T.relative_ample_canonical_trivial_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:59:51.822313+00:00
-- url     : https://prove2.me/submissions/1afdd9c6-b9ce-4bb7-815c-f1fc9deeae32

import Mathlib
import Definitions.hex_6c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeAmpleCanonicalTrivialLocal
import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_e2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeAmpleCanonicalTrivialLocalStatement
import Theorems.hex_35.hex_a4.Thm_GlobalTheory_PolLocal_relAmple_kTriv_of_polAt_generic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O] [CharZero O], IsIntegrallyClosed O → ∀ (t : SAB H (Sp O)), IsProper t.G.hom → GlobalTheory.LN.PolAt t (Out.jK O) → Out.RelAmple t.G t.PP.L ∧ Out.KTriv t.G t.PP.L := by
  first | exact @GlobalTheory.PolLocal.relAmple_kTriv_of_polAt_generic | exact GlobalTheory.PolLocal.relAmple_kTriv_of_polAt_generic | (intros; apply GlobalTheory.PolLocal.relAmple_kTriv_of_polAt_generic <;> assumption)
end _root_.GlobalTheory.T
