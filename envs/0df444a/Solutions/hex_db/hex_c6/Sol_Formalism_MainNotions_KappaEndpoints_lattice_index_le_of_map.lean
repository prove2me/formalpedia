-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.lattice_index_le_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:23:20.921472+00:00
-- url     : https://prove2.me/submissions/79e16c4f-93f6-494b-91dc-1dd5deff4b08

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution {A B A' B' : Submodule (𝓞 E) S.V} (R : S.V → S.V → Prop) (hfin : idx S A' B' ≠ 0)
    (hex : ∀ y ∈ A, ∃ b ∈ A', R y b)
    (hinj : ∀ y₁ ∈ A, ∀ y₂ ∈ A, ∀ b₁ b₂, R y₁ b₁ → R y₂ b₂ → b₁ - b₂ ∈ B' → y₁ - y₂ ∈ B) :
    idx S A B ≤ idx S A' B' := by
  classical
  have hF : Finite (A' ⧸ B'.comap A'.subtype) := Nat.finite_of_card_ne_zero hfin
  choose f hf hR using hex
  let φ : (A ⧸ B.comap A.subtype) → (A' ⧸ B'.comap A'.subtype) := fun q =>
    Submodule.Quotient.mk ⟨f (Quotient.out q).1 (Quotient.out q).2, hf _ _⟩
  refine Nat.card_le_card_of_injective φ ?_
  intro q₁ q₂ h
  have h1 : (⟨f (Quotient.out q₁).1 (Quotient.out q₁).2, hf _ _⟩ : A') -
      ⟨f (Quotient.out q₂).1 (Quotient.out q₂).2, hf _ _⟩ ∈ B'.comap A'.subtype := (Submodule.Quotient.eq _).1 h
  have h2 := hinj _ (Quotient.out q₁).2 _ (Quotient.out q₂).2 _ _ (hR _ _) (hR _ _) h1
  have h3 : (Submodule.Quotient.mk (Quotient.out q₁) : A ⧸ B.comap A.subtype) = Submodule.Quotient.mk (Quotient.out q₂) :=
    (Submodule.Quotient.eq _).2 h2
  have e1 : (Submodule.Quotient.mk (Quotient.out q₁) : A ⧸ B.comap A.subtype) = q₁ := Quotient.out_eq q₁
  have e2 : (Submodule.Quotient.mk (Quotient.out q₂) : A ⧸ B.comap A.subtype) = q₂ := Quotient.out_eq q₂
  rw [← e1, ← e2, h3]
end Formalism.MainNotions.KappaEndpoints
