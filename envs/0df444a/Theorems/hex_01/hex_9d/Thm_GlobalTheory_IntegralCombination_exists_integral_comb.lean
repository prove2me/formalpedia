-- Prove2me | Theorems.hex_01.hex_9d.Thm_GlobalTheory_IntegralCombination_exists_integral_comb
-- name    : GlobalTheory.IntegralCombination.exists_integral_comb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:45:20.404478+00:00
-- url     : https://prove2.me/theorems/019dbfce-4ea4-5878-af1f-113da8763b4e
-- title:
--   Integral Combination: exists integral comb
-- statement:
--   The Integral Combination construction uses the exists integral comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SvalEqZeroOfExpandsAt.lean#L75-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SvalEqZeroOfExpandsAt.lean#L75-L110

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPivot
import Definitions.hex_61.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralBasis
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_16.hex_96.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SvalEqZeroOfExpandsAt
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IntegralCombination
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange GlobalTheory.PullbackValuation
variable {V : Type} [CommRing V] [IsDomain V] {F : Type} [Field F] [Algebra (FractionRing V) F]
variable {MF : Type} [AddCommGroup MF] [Module F MF] {Ix : Type} {n : ℕ}

theorem GlobalTheory.IntegralCombination.exists_integral_comb [IsDiscreteValuationRing V] {ϖ : V} (hϖ : Irreducible ϖ)
    {v : AddValuation F (WithTop ℚ)} (hv : ValOver ϖ F v) {M : Type} [AddCommGroup M] [Module V M]
    (π : M →ₛₗ[toF V F] MF) (w : Fin n → Ix → V) (σ : Fin n → M)
    (h0 : ∀ b : Fin n → V, (∀ i, ∑ p, b p * w p i = 0) → π (∑ p, b p • σ p) = 0)
    (hd : ∀ (b : Fin n → V) (r : V) (u : Ix → V), r ≠ 0 → (∀ i, ∑ p, b p * w p i = r * u i) →
      ∃ τ, ∑ p, b p • σ p = r • τ)
    (c : Fin n → F) (hc : ∀ i, (0 : WithTop ℚ) ≤ v (∑ p, c p * toF V F (w p i))) :
    ∃ (m : ℕ) (c' : Fin m → F) (τ : Fin m → M), (∀ l, (0 : WithTop ℚ) ≤ v (c' l)) ∧
      ∑ p, c p • π (σ p) = ∑ l, c' l • π (τ l) := by sorry
