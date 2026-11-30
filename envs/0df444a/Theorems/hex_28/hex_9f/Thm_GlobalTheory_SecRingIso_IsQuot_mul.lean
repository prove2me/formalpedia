-- Prove2me | Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
-- name    : GlobalTheory.SecRingIso.IsQuot.mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:22:33.991803+00:00
-- url     : https://prove2.me/theorems/289fc317-758f-4363-86ed-d6d9e18ab1eb
-- title:
--   Is Quot: mul
-- statement:
--   The Is Quot construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRingEquiv.lean#L356-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRingEquiv.lean#L356-L360

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}} {L : LB X} {L' : LB X'} {n m k : ℕ}
variable {θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)} {φ φ₁ φ₂ : Z ⟶ X} {ψ : Z ⟶ X'}
variable {hn : 1 ≤ n} {s : H0 L' n}

theorem GlobalTheory.SecRingIso.IsQuot.mul {W : X.Opens} {t u : H0 L n} {t' u' : H0 L m} {p q : H0 L k} {f f' : Γ(X, W)}
    (h : IsQuot t u W f) (h' : IsQuot t' u' W f') (hp : ∀ j, fn p j = fn t j * fn t' j)
    (hq : ∀ j, fn q j = fn u j * fn u' j) : IsQuot p q W (f * f') := by sorry
