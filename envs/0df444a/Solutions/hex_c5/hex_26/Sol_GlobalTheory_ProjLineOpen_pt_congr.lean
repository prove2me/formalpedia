-- Prove2me | solution 1 for GlobalTheory.ProjLineOpen.pt_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:26:13.638618+00:00
-- url     : https://prove2.me/submissions/7be87404-30f1-463e-8241-8dd5b92952fc

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_e9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenSetOfChartsMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjLineOpen
open GlobalTheory.ProjSpace
variable (R : Type) [CommRing R]
namespace GlobalTheory.ProjLineOpen
theorem _root_.solution {A : Type} [CommRing A] {c c' : R →+* A} (hc : c = c') {v v' : Fin 2 → A}
    (hv : Ideal.span (Set.range v) = ⊤) (hv' : Ideal.span (Set.range v') = ⊤) (u : Aˣ) (h : v' = u • v) :
    pt c v hv = pt c' v' hv' := by
  subst hc; exact (pt_eq_pt_iff c hv hv').2 ⟨u, h⟩
end GlobalTheory.ProjLineOpen
