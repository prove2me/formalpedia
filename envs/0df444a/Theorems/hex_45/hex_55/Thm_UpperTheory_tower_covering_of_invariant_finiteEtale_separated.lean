-- Prove2me | Theorems.hex_45.hex_55.Thm_UpperTheory_tower_covering_of_invariant_finiteEtale_separated
-- name    : UpperTheory.tower_covering_of_invariant_finiteEtale_separated
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:28:00.668476+00:00
-- url     : https://prove2.me/theorems/455592d1-78bb-54e2-a312-d3a6ef3cd892
-- title:
--   Upper Theory: tower covering of invariant finite Etale separated
-- statement:
--   The Upper Theory construction uses the tower covering of invariant finite Etale separated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TowerCoveringOfInvariantFiniteEtaleSeparated.lean#L177-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TowerCoveringOfInvariantFiniteEtaleSeparated.lean#L177-L264

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_e3.hex_3d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TowerCoveringOfInvariantFiniteEtaleSeparated
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open GlobalTheory.GalV (HTower Splits)
open UpperTheory.Gal.crystallineComparison.Mod (Std TjD TjE KSOKE)
open scoped TensorProduct
attribute [local instance] Ideal.Quotient.field
open UpperTheory.Gal.Int.Geo
open UpperTheory.TraceConjugationCover

theorem UpperTheory.tower_covering_of_invariant_finiteEtale_separated :
    PiInv → PiFet → PiSep → SplitOf → KSCover := by sorry
