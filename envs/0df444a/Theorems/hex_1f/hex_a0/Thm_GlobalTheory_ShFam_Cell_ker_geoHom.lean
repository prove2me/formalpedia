-- Prove2me | Theorems.hex_1f.hex_a0.Thm_GlobalTheory_ShFam_Cell_ker_geoHom
-- name    : GlobalTheory.ShFam.Cell.ker_geoHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:18:38.896094+00:00
-- url     : https://prove2.me/theorems/1fa08b89-be5e-5857-b4b8-aecf5034dd29
-- title:
--   Cell: ker geo Hom
-- statement:
--   The Cell construction uses the ker geo Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerGeoHom.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerGeoHom.lean#L26-L28

import Mathlib
import Definitions.hex_8b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameIn
import Definitions.hex_25.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerGeoHom
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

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
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Cell
variable {P : Type} [CommRing P]

theorem GlobalTheory.ShFam.Cell.ker_geoHom (t : PrimeSpectrum P) : RingHom.ker (geoHom t) = t.asIdeal := by sorry
