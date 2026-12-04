-- Prove2me | Theorems.hex_25.hex_b5.Thm_GlobalTheory_GenericFibreGeom_isIso_stalkMap_of_flat_of_isPreimmersion
-- name    : GlobalTheory.GenericFibreGeom.isIso_stalkMap_of_flat_of_isPreimmersion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:19.756333+00:00
-- url     : https://prove2.me/theorems/25b55bcf-b358-5788-b1b9-f41b37d30637
-- title:
--   Generic Fibre Geom: is Iso stalk Map of flat of is Preimmersion
-- statement:
--   The Generic Fibre Geom construction uses the is Iso stalk Map of flat of is Preimmersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericFibrePreimmersionIntegral.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericFibrePreimmersionIntegral.lean#L16-L26

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_9d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkGenerizationGermCompat
import Definitions.hex_26.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibrePreimmersionIntegral
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
  ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
open GlobalTheory GlobalTheory.GenericFibreGeom

theorem GlobalTheory.GenericFibreGeom.isIso_stalkMap_of_flat_of_isPreimmersion {X Y : Scheme.{0}} (j : X ⟶ Y) [IsPreimmersion j]
    [Flat j] (x : X) : IsIso (j.stalkMap x) := by sorry
