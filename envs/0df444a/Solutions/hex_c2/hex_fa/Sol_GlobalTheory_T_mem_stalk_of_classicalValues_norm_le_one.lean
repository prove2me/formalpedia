-- Prove2me | solution 1 for GlobalTheory.T.mem_stalk_of_classicalValues_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:03:26.62376+00:00
-- url     : https://prove2.me/submissions/970baa32-10e4-4892-9e15-c21dbead338e

import Mathlib
import Definitions.hex_3e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStalkOfClassicalValuesNormLeOne
import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_4f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RegularOfBoundedAtPadicAlgClPoints
import Definitions.hex_f4.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalPointCentredClosedPointArithmetic
import Definitions.hex_93.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStalkOfClassicalValuesNormLeOneStatement
import Theorems.hex_01.hex_f6.Thm_GlobalTheory_Poinc_mem_O_of_norm_val_le_one
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (o' Ω : Type) [CommRing o'] [Field Ω] [Algebra o' Ω] [ArithBase o' Ω] (M : RatModel o' Ω), ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M.Z → ∀ (U₀ : M.Z.Opens), (U₀ : Set M.Z).Nonempty → ∀ x : M.Z, IsClosed ({x} : Set M.Z) → ∀ f ∈ M.ringOn (U₀ : Set M.Z), (∀ (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z), M.Cen U₀ x y → ‖M.val (gPt p ≫ y) f‖ ≤ 1) → f ∈ M.O x := by
  first | exact @GlobalTheory.Poinc.mem_O_of_norm_val_le_one | exact GlobalTheory.Poinc.mem_O_of_norm_val_le_one | (intros; apply GlobalTheory.Poinc.mem_O_of_norm_val_le_one <;> assumption)
end _root_.GlobalTheory.T
