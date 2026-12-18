-- Prove2me | Theorems.hex_3f.hex_ba.Thm_GlobalTheory_ChartSep_eq_one_of_tangent_pow
-- name    : GlobalTheory.ChartSep.eq_one_of_tangent_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:11:57.746676+00:00
-- url     : https://prove2.me/theorems/3fba763d-5c70-5307-b068-8e5ffcbb3df8
-- title:
--   Chart Sep: eq one of tangent pow
-- statement:
--   The Chart Sep construction uses the eq one of tangent pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPrechartPointsSeparate.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPrechartPointsSeparate.lean#L18-L33

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_b3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowEqScaleAndExistsUniqueTorsion
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPointsGenericFiniteStatement
import Definitions.hex_ec.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFiniteFreePointsSeparateStatement
import Definitions.hex_66.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparate
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartSep

theorem GlobalTheory.ChartSep.eq_one_of_tangent_pow {R k : Type} [CommRing R] [CommRing k] [Algebra R k] {G : Over (Sp R)} [GrpObj G]
    {N : ℕ} (hN : IsUnit (N : k)) (y : ReciprocityTheory.ChartRestriction.G.Pdiv.specO R (DualNumber k) ⟶ G)
    (hy : ReciprocityTheory.ChartRestriction.G.Pdiv.ptMap (TrivSqZeroExt.fstHom R k k) ≫ y = 1) (hyN : y ^ N = 1) : y = 1 := by sorry
