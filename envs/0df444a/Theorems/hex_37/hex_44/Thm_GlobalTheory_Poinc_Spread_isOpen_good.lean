-- Prove2me | Theorems.hex_37.hex_44.Thm_GlobalTheory_Poinc_Spread_isOpen_good
-- name    : GlobalTheory.Poinc.Spread.isOpen_good
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:32:18.940593+00:00
-- url     : https://prove2.me/theorems/3744b893-28c0-5ea1-ac88-9abf6a1cb803
-- title:
--   Spread: is Open good
-- statement:
--   The Spread construction uses the is Open good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpreadRegularDivLocalEquationsProperFibre.lean#L9-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpreadRegularDivLocalEquationsProperFibre.lean#L9-L32

import Mathlib
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_13.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpreadRegularDivLocalEquationsProperFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.ZH GlobalTheory.Poinc
open GlobalTheory.SiegelTor
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Spread

theorem GlobalTheory.Poinc.Spread.isOpen_good {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω)
    (D : EffCartierData M.Z) (G : Ω) :
    IsOpen {x' : M.Z | ∀ f', EqAt M D x' f' → G / f' ∈ M.O x'} := by sorry
