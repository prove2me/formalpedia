-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations.IsRankPart.charpoly_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:22:30.07989+00:00
-- url     : https://prove2.me/submissions/a2e8b995-1429-4488-8c61-446366a27854

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4f.hex_b3.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FrobeniusRankParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
namespace GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations
namespace IsRankPart
theorem _root_.solution {i : N.Loc} {x : N.X i} {ρ' : G H.E N.Om →* GL (Fin R.r) (N.O i)}
    (h : IsRankPart N i x ρ') {r : G H.E N.Om →* GL (Fin R.nV) (N.O i)} (hr : IsHeckeGalois N i x r)
    {w : PlE H} (hw : SplitOut N i w) {B : ValuationSubring N.Om} {σ : G H.E N.Om}
    (hB : IsPlaceOver (F := H.E) B w) (hσ : IsFrob (F := H.E) B (normV w) σ) :
    ((r σ : GL (Fin R.nV) (N.O i)) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)).charpoly =
      ((ρ' σ : GL (Fin R.r) (N.O i)) : Matrix (Fin R.r) (Fin R.r) (N.O i)).charpoly *
        ∏ c ∈ Finset.Icc 1 R.t, (X - C ((N.chi i c σ : (N.O i)ˣ) : N.O i)) := by
  rw [hr.2.2 w hw B σ hB hσ, h.2.2 w hw B σ hB hσ]
end IsRankPart
end GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations
