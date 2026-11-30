-- Prove2me | solution 1 for GlobalTheory.ThetaValueIdentityCompare.rhs_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:25.716345+00:00
-- url     : https://prove2.me/submissions/e1b04432-b0a9-47b3-9923-a9b4a7d0b0d7

import Mathlib
import Definitions.hex_e3.hex_83.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HarmonicValueSplitOfExtension
import Definitions.hex_bb.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ThetaValueRamifiedExtension
import Definitions.hex_28.hex_35.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FirstFormIffSecondForm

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
open GlobalTheory GlobalTheory.ThetaValueIdentityCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaValueRamifiedExtension
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable [StarRing (𝓞 E)]
namespace GlobalTheory.ThetaValueIdentityCompare
theorem _root_.solution {V : CDVR} {io : c.F →+* V.Fr} {y : IntFr Xo c V io} (C : IntegralChartA3 Xo c V io y) {n : ℕ}
    (P : MvPolynomial (LtN Dw n) c.F) (g : Fin n → Germ.PS V.Fr 1 (chD C.ch)) :
    letI := io.toAlgebra
    io (((l.M : c.F) ^ P.totalDegree)⁻¹) *
        ∑ mo ∈ (P.map io).support, (P.map io).coeff mo *
          ∏ b, C.ch.B.nabVal V.Fr C.ch.h H.w0 (l.M ^ 2) (g b) C.ch.uvec (MvPolynomial.monomial (colOf mo b) 1) =
      ((l.M : V.Fr) ^ P.totalDegree)⁻¹ * harmComb C P g := by
  rw [map_inv₀, map_pow, map_natCast, MvPolynomial.support_map_of_injective P io.injective]
  refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
  rw [MvPolynomial.coeff_map]
end GlobalTheory.ThetaValueIdentityCompare
