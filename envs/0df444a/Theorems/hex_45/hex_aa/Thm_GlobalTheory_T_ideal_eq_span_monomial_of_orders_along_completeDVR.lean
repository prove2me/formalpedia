-- Prove2me | Theorems.hex_45.hex_aa.Thm_GlobalTheory_T_ideal_eq_span_monomial_of_orders_along_completeDVR
-- name    : GlobalTheory.T.ideal_eq_span_monomial_of_orders_along_completeDVR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:49:12.111299+00:00
-- url     : https://prove2.me/theorems/45aab173-88b7-5625-b8f2-7f2eb4e3b33e
-- title:
--   T: ideal eq span monomial of orders along complete DVR
-- statement:
--   The T construction uses the ideal eq span monomial of orders along complete DVR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealEqSpanMonomialOfOrdersAlongCompleteDVRStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealEqSpanMonomialOfOrdersAlongCompleteDVRStatement.lean#L10-L11

import Mathlib
import Definitions.hex_62.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealEqSpanMonomialOfOrdersAlongCompleteDVR
import Definitions.hex_65.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_USt
import Definitions.hex_cc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealEqSpanMonomialOfOrdersAlongCompleteDVRStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ideal_eq_span_monomial_of_orders_along_completeDVR : ∀ (k : Type) [Field k] [CharZero k] (m e : ℕ) (I : Ideal (ChartRing k m e)) (a : Fin m → ℕ), (∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], GlobalTheory.LN.CDvr W → ∀ ψ : ChartRing k m e →+* W, Function.Injective ψ → IsLocalHom ψ → I.map ψ = Ideal.span {ψ (∏ i, bdParam k m e i ^ a i)}) → I = Ideal.span {∏ i, bdParam k m e i ^ a i} := by sorry
