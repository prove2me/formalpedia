-- Prove2me | solution 1 for GlobalTheory.Poinc.Tors.ValPair.exists_coef_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:31:28.225461+00:00
-- url     : https://prove2.me/submissions/52f32826-f13d-4977-94d9-b5c7ef02f07f

import Mathlib
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
import Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfFiniteOrderAny
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionValueAtTorsionPointEqSumTerms
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_0c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumIOfFinite
import Definitions.hex_8f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpandsFScale
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaTableAlgClosedCompleteSingleValued
import Definitions.hex_d5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueEqAdicSumAtImageOfZeroPair
import Theorems.hex_f0.hex_fa.Thm_GlobalTheory_ExpFieldCompare_exists_expandsF_scale
import Theorems.hex_47.hex_ab.Thm_GlobalTheory_ExpFieldCompare_expandsF_iff
import Theorems.hex_d9.hex_78.Thm_GlobalTheory_UT_CoefBasic_coef_basic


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
open scoped CategoryTheory.Obj
open GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Tors GlobalTheory.Poinc.Tors.ValPair
open GlobalTheory.UT.CoefBasic GlobalTheory.AdicSum
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {F : Type} [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F]
omit [CharZero R] [IsAlgClosed F]
namespace GlobalTheory.Poinc.Tors.ValPair
theorem _root_.solution (U : Unif I D A G) {w₀ w₁ : W0 U.toUnifPre} (h₀ : w₀.IsGen) (h₁ : w₁.IsGen) (k : ℕ) :
    ∃ d : F, d ≠ 0 ∧ ∀ (t : SecA A F k) s, U.ExpandsF F k w₀ t s → ∃ s', U.ExpandsF F k w₁ t s' ∧
      ∀ (g : GtPtF D.toPre F) (w : Frm D.toPre F k g.b), w.IsGen → coef s g w = fun χ => d * coef s' g w χ := by
  obtain ⟨d, hd, H⟩ := GlobalTheory.ExpFieldCompare.exists_expandsF_scale U.toUnifPre F k ⟨w₁, h₁⟩ ⟨w₀, h₀⟩
  refine ⟨d⁻¹, inv_ne_zero hd, fun t s hs => ⟨d • s,
    (GlobalTheory.ExpFieldCompare.expandsF_iff U.toUnifPre F ⟨w₁, h₁⟩ t _).2
      (H t s ((GlobalTheory.ExpFieldCompare.expandsF_iff U.toUnifPre F ⟨w₀, h₀⟩ t _).1 hs)), fun g w hw => funext fun χ => ?_⟩⟩
  have lin := ((coef_basic R D.toPre F k g).2.2 w hw).2.1
  have a := lin s s (d - 1) χ
  rw [show (d - 1) • s + s = d • s by rw [sub_smul, one_smul, sub_add_cancel]] at a
  rw [a]
  field_simp
  ring
end GlobalTheory.Poinc.Tors.ValPair
