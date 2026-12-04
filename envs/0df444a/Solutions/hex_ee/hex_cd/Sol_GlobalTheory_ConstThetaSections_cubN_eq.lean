-- Prove2me | solution 1 for GlobalTheory.ConstThetaSections.cubN_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:51:03.09801+00:00
-- url     : https://prove2.me/submissions/9c4f6635-24ca-44f1-8da1-7c7320f51293

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_05.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValFeTranslate
import Theorems.hex_9d.hex_f9.Thm_GlobalTheory_ConstThetaSections_th_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.ConstThetaSections
open FrameValue TwistedTheta ConstFam SymmetricSemicharacter CubeValues ReciprocityTheory.ChartRestriction.G.DVR
variable {D : Out.DegPre ℂ} {g : ℕ} {u : HolUnif D.P.A D.P.L g} {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ}
namespace GlobalTheory.ConstThetaSections
theorem _root_.solution (h : u.IsAH Hm χ) (j : ℕ) (a m x : Fin g → ℂ) :
    cubN (th D (T := 𝟙_ (Over (Sp ℂ))) pt (chartAt D.P.isLB)) j (u.ex a) (u.ex m) (u.ex x) =
      stU (frU u D.P.isLB (a + j • m + x) * (frU u D.P.isLB (a + j • m))⁻¹ * (frU u D.P.isLB (a + x))⁻¹ *
        frU u D.P.isLB a * ((frU u D.P.isLB (m + x))⁻¹ * frU u D.P.isLB m * frU u D.P.isLB x *
          (frU u D.P.isLB 0)⁻¹) ^ j) := by
  induction j with
  | zero => simp [cubN]
  | succ n ih =>
    rw [cubN, Finset.prod_range_succ, ← cubN, ih, ← ex_nsmul, ← u.ex_add, th_eq h, ← map_mul, succ_nsmul,
      ← add_assoc a]
    refine congrArg stU ?_
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_pow]
    module
end GlobalTheory.ConstThetaSections
