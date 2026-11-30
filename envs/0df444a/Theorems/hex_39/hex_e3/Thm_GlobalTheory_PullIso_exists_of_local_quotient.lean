-- Prove2me | Theorems.hex_39.hex_e3.Thm_GlobalTheory_PullIso_exists_of_local_quotient
-- name    : GlobalTheory.PullIso.exists_of_local_quotient
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:25:39.971858+00:00
-- url     : https://prove2.me/theorems/39e3c0eb-d942-4175-b837-f020100dee77
-- title:
--   Pull Iso: exists of local quotient
-- statement:
--   The Pull Iso construction uses the exists of local quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LbIsoPowOfHermFormPullEq.lean#L41-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LbIsoPowOfHermFormPullEq.lean#L41-L73

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_26.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoPowOfHermFormPullEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory
open GlobalTheory.PullIso
open CubeValues SymmetricSemicharacter ComplexPoints
variable {X : Scheme.{0}}

theorem GlobalTheory.PullIso.exists_of_local_quotient (p : X ⟶ Sp ℂ) [LocallyOfFiniteType p] [IsReduced X]
    {E I : Type} (e : E → (Sp ℂ ⟶ X)) (he : ∀ x : Sp ℂ ⟶ X, x ≫ p = 𝟙 _ → ∃ z, e z = x)
    (W : X.Opens) (φ : E → ℂ) (a b : I → Γ(X, W))
    (hb : ∀ z, ⊤ ≤ e z ⁻¹ᵁ W → ∃ i, valAt' (e z) W (b i) ≠ 0)
    (hab : ∀ i z, ⊤ ≤ e z ⁻¹ᵁ W → valAt' (e z) W (a i) = φ z * valAt' (e z) W (b i)) :
    ∃ c : Γ(X, W), ∀ z, ⊤ ≤ e z ⁻¹ᵁ W → valAt' (e z) W c = φ z := by sorry
