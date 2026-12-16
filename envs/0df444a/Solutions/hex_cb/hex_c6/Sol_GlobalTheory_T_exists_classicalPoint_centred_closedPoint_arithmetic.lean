-- Prove2me | solution 1 for GlobalTheory.T.exists_classicalPoint_centred_closedPoint_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:09:33.820265+00:00
-- url     : https://prove2.me/submissions/135933a7-52c8-443b-870f-2de6fcebbb51

import Mathlib
import Definitions.hex_f4.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalPointCentredClosedPointArithmetic
import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_15.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalPointCentredClosedPointArithmeticStatement
import Theorems.hex_84.hex_ad.Thm_GlobalTheory_Poinc_exists_cen_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (M : RatModel o Ω) (x : M.Z), IsClosed ({x} : Set M.Z) → ∀ U : M.Z.Opens, (U : Set M.Z).Nonempty → ∃ (p : ℕ) (_ : Fact p.Prime) (y : Sp (OO p) ⟶ M.Z), M.Cen U x y := by
  first | exact @GlobalTheory.Poinc.exists_cen_main | exact GlobalTheory.Poinc.exists_cen_main | (intros; apply GlobalTheory.Poinc.exists_cen_main <;> assumption)
end _root_.GlobalTheory.T
