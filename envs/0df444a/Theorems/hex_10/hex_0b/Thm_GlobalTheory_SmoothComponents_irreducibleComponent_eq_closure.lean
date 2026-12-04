-- Prove2me | Theorems.hex_10.hex_0b.Thm_GlobalTheory_SmoothComponents_irreducibleComponent_eq_closure
-- name    : GlobalTheory.SmoothComponents.irreducibleComponent_eq_closure
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:37:35.060141+00:00
-- url     : https://prove2.me/theorems/100ba806-7d75-59e0-9eb9-10a04d7fc329
-- title:
--   Smooth Components: irreducible Component eq closure
-- statement:
--   The Smooth Components construction uses the irreducible Component eq closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralClopenDecompositionOfSmooth.lean#L15-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralClopenDecompositionOfSmooth.lean#L15-L37

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a5.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralClopenDecompositionOfSmooth
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SmoothComponents
open Topology TopologicalSpace

theorem GlobalTheory.SmoothComponents.irreducibleComponent_eq_closure (Z : Scheme.{0})
    (hdom : ∀ x : Z, IsDomain (Z.presheaf.stalk x)) {C : Set Z} (hC : C ∈ irreducibleComponents Z)
    {x : Z} (hx : x ∈ C) :
    haveI := hdom x
    C = closure {Z.fromSpecStalk x (genericPoint (Spec (Z.presheaf.stalk x)))} := by sorry
