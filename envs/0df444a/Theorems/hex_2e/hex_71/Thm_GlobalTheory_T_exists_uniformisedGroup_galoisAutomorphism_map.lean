-- Prove2me | Theorems.hex_2e.hex_71.Thm_GlobalTheory_T_exists_uniformisedGroup_galoisAutomorphism_map
-- name    : GlobalTheory.T.exists_uniformisedGroup_galoisAutomorphism_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:44:17.533167+00:00
-- url     : https://prove2.me/theorems/2e71671d-125f-5b5f-943a-d36f151cd8bb
-- title:
--   T: exists uniformised Group galois Automorphism map
-- statement:
--   The T construction uses the exists uniformised Group galois Automorphism map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedGroupGaloisAutomorphismMapStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedGroupGaloisAutomorphismMapStatement.lean#L11-L12

import Mathlib
import Definitions.hex_96.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedGroupGaloisAutomorphismMap
import Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMap
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationDeterminedByDegenerationDataNormalStatement
import Definitions.hex_4a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedGroupGaloisAutomorphismMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_uniformisedGroup_galoisAutomorphism_map : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (R' : Type) [CommRing R'] [IsDomain R'] [IsLocalRing R'] (ρ : R →+* R'), FinExt ρ → ∀ (D : DegData R (maximalIdeal R)) (D' : DegData R' (maximalIdeal R')) (hD : IsPullDeg ρ D.toPre D'.toPre) (A' : PolAV (Sp (FractionRing R'))) (G' : Over (Sp R')) [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G' → ∀ (U' : Unif (maximalIdeal R') D' A' G') (σ : Gal ρ), ∃ a, GalMap hD U' σ a := by sorry
