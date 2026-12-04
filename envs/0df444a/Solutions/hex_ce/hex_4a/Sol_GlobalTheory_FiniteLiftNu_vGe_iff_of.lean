-- Prove2me | solution 1 for GlobalTheory.FiniteLiftNu.vGe_iff_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:18:54.04248+00:00
-- url     : https://prove2.me/submissions/0cf90584-0cfd-42b5-b9ff-5855e95a2e39

import Mathlib
import Definitions.hex_51.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NuChain
import Definitions.hex_96.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricLiftActsRootOfUnityOnExpansions
import Definitions.hex_85.hex_27.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NuGeIffOfIsActOfOfPowEqOne
import Definitions.hex_b4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistingStatementsOfLaws
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_7a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_VGeIffExtended
import Theorems.hex_28.hex_f1.Thm_GlobalTheory_FiniteLiftNu_eq_sum_iff
import Theorems.hex_b2.hex_01.Thm_GlobalTheory_FiniteLiftNu_secScal_one_iff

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FiniteLiftNu
open IsLocalRing ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {D : DegData V (maximalIdeal V)}
  {F : Type} [Field F] [Algebra (FractionRing V) F] {k : ℕ} {α : D.toPre.X}
namespace GlobalTheory.FiniteLiftNu
theorem _root_.solution (v : AddValuation F (WithTop ℚ)) (p : IntTerm D k α → FamTerm D.toPre F k α)
    (hp : ∀ σ y J, Good D.toPre.P.L y J →
      sval (p σ) (𝟙 _) y J = sval σ (𝟙 _ ≫ (DegPre.prB D.toPre F).left) y J)
    (s : FamTerm D.toPre F k α) (r : ℚ) :
    VGe D F v k α s r ↔ ∃ (n : ℕ) (a : Fin n → F) (σ : Fin n → IntTerm D k α),
      (∀ i, ((r : ℚ) : WithTop ℚ) ≤ v (a i)) ∧ s = ∑ i, a i • p (σ i) := by
  constructor
  · rintro ⟨n, a, σ, σF, h₁, h₂, h₃⟩
    obtain rfl : σF = fun i => p (σ i) := funext fun i => (secScal_one_iff (σ i) _ _ (hp _)).1 (h₁ i)
    exact ⟨n, a, σ, h₂, (eq_sum_iff s a _).1 h₃⟩
  · rintro ⟨n, a, σ, h₂, h₃⟩
    exact ⟨n, a, σ, fun i => p (σ i), fun i => (secScal_one_iff (σ i) _ _ (hp _)).2 rfl, h₂, (eq_sum_iff s a _).2 h₃⟩
end GlobalTheory.FiniteLiftNu
