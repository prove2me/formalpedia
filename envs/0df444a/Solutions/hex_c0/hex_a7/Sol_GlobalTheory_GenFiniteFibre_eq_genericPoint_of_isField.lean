-- Prove2me | solution 1 for GlobalTheory.GenFiniteFibre.eq_genericPoint_of_isField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:47:35.082488+00:00
-- url     : https://prove2.me/submissions/d9c359cd-700c-4711-9db6-074eec0c5435

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFiniteCompDegreeMul
import Definitions.hex_8e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPreimageGeneric
import Theorems.hex_eb.hex_b5.Thm_GlobalTheory_GenFiniteFibre_eq_bot_of_isField
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenFiniteFibre
namespace GlobalTheory.GenFiniteFibre
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] (x : X)
    (h : IsField (X.presheaf.stalk x)) : x = genericPoint X := by
  have hη : genericPoint X ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact genericPoint_specializes x
  obtain ⟨p, hp⟩ := hη
  have hx : X.fromSpecStalk x (IsLocalRing.closedPoint (X.presheaf.stalk x)) = x :=
    Scheme.fromSpecStalk_closedPoint
  have : p = IsLocalRing.closedPoint (X.presheaf.stalk x) :=
    PrimeSpectrum.ext ((@eq_bot_of_isField _ _ h _ p.2).trans (eq_bot_of_isField h _).symm)
  rw [← hp, this, hx]
end GlobalTheory.GenFiniteFibre
