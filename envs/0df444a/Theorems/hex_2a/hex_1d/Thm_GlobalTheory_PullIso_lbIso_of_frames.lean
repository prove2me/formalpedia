-- Prove2me | Theorems.hex_2a.hex_1d.Thm_GlobalTheory_PullIso_lbIso_of_frames
-- name    : GlobalTheory.PullIso.lbIso_of_frames
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:58:34.494718+00:00
-- url     : https://prove2.me/theorems/2a1dbbd2-fbf8-4269-b3e3-b556e2a36260
-- title:
--   Pull Iso: lb Iso of frames
-- statement:
--   The Pull Iso construction uses the lb Iso of frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LbIsoPowOfHermFormPullEq.lean#L99-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LbIsoPowOfHermFormPullEq.lean#L99-L130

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

theorem GlobalTheory.PullIso.lbIso_of_frames (p : X ⟶ Sp ℂ) [LocallyOfFiniteType p] [IsReduced X]
    {E : Type} (e : E → (Sp ℂ ⟶ X)) (he : ∀ x : Sp ℂ ⟶ X, x ≫ p = 𝟙 _ → ∃ z, e z = x)
    (M N : LB X) (α : M.ι → E → ℂ) (β : N.ι → E → ℂ)
    (hα : ∀ i z, ⊤ ≤ e z ⁻¹ᵁ M.U i → α i z ≠ 0) (hβ : ∀ i z, ⊤ ≤ e z ⁻¹ᵁ N.U i → β i z ≠ 0)
    (hα' : ∀ i j z, ⊤ ≤ e z ⁻¹ᵁ M.U i → ⊤ ≤ e z ⁻¹ᵁ M.U j →
      α i z = valAt' (e z) (M.U i ⊓ M.U j) (M.g i j).val * α j z)
    (hβ' : ∀ i j z, ⊤ ≤ e z ⁻¹ᵁ N.U i → ⊤ ≤ e z ⁻¹ᵁ N.U j →
      β i z = valAt' (e z) (N.U i ⊓ N.U j) (N.g i j).val * β j z)
    (h : ∀ i j, ∃ c : Γ(X, M.U i ⊓ N.U j), ∀ z, ⊤ ≤ e z ⁻¹ᵁ (M.U i ⊓ N.U j) →
      valAt' (e z) _ c = α i z / β j z) : LBIso N M := by sorry
