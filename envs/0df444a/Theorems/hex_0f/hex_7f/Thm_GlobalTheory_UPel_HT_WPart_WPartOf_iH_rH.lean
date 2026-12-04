-- Prove2me | Theorems.hex_0f.hex_7f.Thm_GlobalTheory_UPel_HT_WPart_WPartOf_iH_rH
-- name    : GlobalTheory.UPel.HT.WPart.WPartOf.iH_rH
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:46:21.634413+00:00
-- url     : https://prove2.me/theorems/0f7f129c-45d7-57aa-804b-5bf436d1b2d7
-- title:
--   WPart Of: i H r H
-- statement:
--   The WPart Of construction uses the i H r H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsCompletionAt.lean#L102-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsCompletionAt.lean#L102-L102

import Mathlib
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRankOneIdem
import Definitions.hex_bb.hex_51.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_RangeOnLieUnitEOne
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_3f.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCompletionAt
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.WPart
open GlobalTheory.UPel.HT GlobalTheory.VDiv GlobalTheory.VDefo GlobalTheory.MoritaHT GlobalTheory.IwLevel GlobalTheory.DrinLev.HT IsLocalRing
variable {p : ℕ} [Fact p.Prime]
variable {D : Datum p} {Ow : Type} [CommRing Ow] [Algebra ℤ_[p] Ow] {b : Base D Ow} {i₀ : Fin D.a}
open GlobalTheory.UPel.HT.WPart.WPartOf
variable {πw : WProj D b i₀} {T : Type} [CommRing T] [Algebra Ow T] {A : Over (Sp T)} [GrpObj A]
  [IsCommMonObj A] {a : Out.RingAct A D.O} {H : VarpiDivModule p Ow T}

theorem GlobalTheory.UPel.HT.WPart.WPartOf.iH_rH (w : WPartOf πw A a H) : w.iH ≫ w.rH = 𝟙 H.G := by sorry
