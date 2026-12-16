-- Prove2me | Theorems.hex_0f.hex_d9.Thm_GlobalTheory_HTConst_exists_intValuation_eq
-- name    : GlobalTheory.HTConst.exists_intValuation_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:44:00.007366+00:00
-- url     : https://prove2.me/theorems/0fd9ac62-9b23-5038-b45b-333415c7df58
-- title:
--   HTConst: exists int Valuation eq
-- statement:
--   The HTConst construction uses the exists int Valuation eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RootsOfUnityAndPValuation.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RootsOfUnityAndPValuation.lean#L28-L30

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
import Definitions.hex_4b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
attribute [local instance] Over.cartesianMonoidalCategory
open IsDedekindDomain UniqueFactorizationMonoid
open GlobalTheory GlobalTheory.HTConst

theorem GlobalTheory.HTConst.exists_intValuation_eq {R : Type} [CommRing R] [IsDedekindDomain R] (w : HeightOneSpectrum R) {x : R}
    (hx : x ≠ 0) : ∃ n : ℕ, w.intValuation x = WithZero.exp (-(n : ℤ)) := by sorry
