-- Prove2me | solution 1 for GlobalTheory.T.proper_of_abelian_everywhere
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:34:02.860475+00:00
-- url     : https://prove2.me/submissions/0c9f26a2-3bf7-415a-a000-93ec906fe640

import Mathlib
import Definitions.hex_59.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProperOfAbelianEverywhere
import Mathlib
import Definitions.hex_90.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpansAt
import Definitions.hex_73.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProperOfAbelianEverywhereStatement
import Theorems.hex_46.hex_2c.Thm_GlobalTheory_ProperOfAbelianFibres_isProper_of_polAt_of_abLocus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.RayEv
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharZero R] (t : SAB H (Sp R)), GlobalTheory.LN.PolAt t (jK R) → abLocus t.G = Set.univ → IsProper t.G.hom := by
  first | exact @GlobalTheory.ProperOfAbelianFibres.isProper_of_polAt_of_abLocus | exact GlobalTheory.ProperOfAbelianFibres.isProper_of_polAt_of_abLocus | (intros; apply GlobalTheory.ProperOfAbelianFibres.isProper_of_polAt_of_abLocus <;> assumption)
end _root_.GlobalTheory.T
