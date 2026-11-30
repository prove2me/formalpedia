-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.RamifiedPlaceAnyLevel.RamPlaceAnyLevel.base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:07:06.092748+00:00
-- url     : https://prove2.me/submissions/4119c8b7-57cf-4372-85db-d27e8d5841fc

import Mathlib
import Definitions.hex_e3.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlace
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_d4.hex_85.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SlopeTestRemainingChoices
import Definitions.hex_3a.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_RamifiedPlaceAnyLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RamifiedPlaceAnyLevel
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
namespace GlobalTheory.IndefiniteRowSideFullHecke.RamifiedPlaceAnyLevel
namespace RamPlaceAnyLevel
theorem _root_.solution (hG : RamPlaceAnyLevel) :
    ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) [StarRing (𝓞 D.host.E)],
    (∀ a : 𝓞 D.host.E, star a = T.Q.H.bar a) →
    ∀ (Tc : CDVR) (io : T.Q.c.F →+* Tc.Fr) (yI : IntFr (T.Q.Xo j) T.Q.c Tc io) (e : ℕ)
      (la : HeightOneSpectrum (𝓞 T.Q.c.F)), OverLa la Tc.V io e → yI.IsAlg →
      ∀ p ∈ D.host.condN.primeFactors, ((p : 𝓞 T.Q.c.F) ∈ la.asIdeal) →
      ∀ (C : IntegralChartA3 (T.Q.Xo j) T.Q.c Tc io yI) (k : ℕ) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ)
        (P : MvPolynomial (LtN (T.Q.Dw j) n) Tc.Fr), P ∈ FFV (Dw := T.Q.Dw j) Tc a n →
        ∀ f : Fin n → Germ.PS Tc.Fr 1 (chD C.ch), (∀ b, IsIntPS Tc (f b)) →
          (((-(((vLa la (p : T.Q.c.F) : ℤ) : ℝ) * D.host.vdH p * (Formalism.L2.Pj.DF (T.Q.Dw j) a : ℝ) / 2)) : ℝ) : EReal) ≤
            nval Tc.V e (harmVal C k P f) :=
  fun D T h j hj _ hs => hG D T h j hj hs T.Q.l (T.Q.Xo j) T.Q.c
end RamPlaceAnyLevel
end GlobalTheory.IndefiniteRowSideFullHecke.RamifiedPlaceAnyLevel
