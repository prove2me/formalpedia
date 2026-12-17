-- Prove2me | Theorems.hex_1c.hex_e3.Thm_P2M_GlobalTheory_CoboundaryRoots_mul_mul_mul_inv_inv__d4ed946b5f0c
-- name    : P2M_GlobalTheory_CoboundaryRoots_mul_mul_mul_inv_inv__d4ed946b5f0c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:52:00.72603+00:00
-- url     : https://prove2.me/theorems/1ce39a8e-c62c-5ac8-bab9-9454606cc1db
-- title:
--   P2 M Global Theory Coboundary Roots mul mul mul inv inv  d4ed946b5f0c: P2 M Global Theory Coboundary Roots mul mul mul inv inv  d4ed946b5f0c
-- statement:
--   The P2 M Global Theory Coboundary Roots mul mul mul inv inv  d4ed946b5f0c construction uses the P2 M Global Theory Coboundary Roots mul mul mul inv inv  d4ed946b5f0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricTwoCocycleFreeAbelianIsCoboundary.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricTwoCocycleFreeAbelianIsCoboundary.lean#L24-L26

import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_39.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricTwoCocycleFreeAbelianIsCoboundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CoboundaryRoots
variable {X : Type} [AddCommGroup X] {A : Type} [CommGroup A]

theorem P2M_GlobalTheory_CoboundaryRoots_mul_mul_mul_inv_inv__d4ed946b5f0c (x y z : A) : x * y * z * x⁻¹ * y⁻¹ = z := by sorry

alias «GlobalTheory».«CoboundaryRoots».«mul_mul_mul_inv_inv'» := P2M_GlobalTheory_CoboundaryRoots_mul_mul_mul_inv_inv__d4ed946b5f0c
