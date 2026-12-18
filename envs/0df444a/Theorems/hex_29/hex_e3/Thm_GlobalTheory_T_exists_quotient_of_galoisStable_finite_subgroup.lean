-- Prove2me | Theorems.hex_29.hex_e3.Thm_GlobalTheory_T_exists_quotient_of_galoisStable_finite_subgroup
-- name    : GlobalTheory.T.exists_quotient_of_galoisStable_finite_subgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:48:15.596548+00:00
-- url     : https://prove2.me/theorems/29e36fd7-5ac2-5746-a019-824479492a1c
-- title:
--   T: exists quotient of galois Stable finite subgroup
-- statement:
--   The T construction uses the exists quotient of galois Stable finite subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuotientOfGaloisStableFiniteSubgroupStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuotientOfGaloisStableFiniteSubgroupStatement.lean#L10-L11

import Mathlib
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientOfGaloisStableFiniteSubgroup
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_94.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientOfGaloisStableFiniteSubgroupStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_quotient_of_galoisStable_finite_subgroup : ∀ (K : Type) [Field K] (A : AbVar K) (G : Subgroup A.Pt), Finite G → ((Nat.card G : ℕ) : K) ≠ 0 → (∀ (σ : Gal K) (x : A.Pt), x ∈ G → galPts A.X σ x ∈ G) → ∃ (B : AbVar K) (q : A ⟶ B), IsIsogeny q ∧ deg q = Nat.card G ∧ (ptMap q).ker = G ∧ ∀ (C : AbVar K) (f : A ⟶ C), G ≤ (ptMap f).ker → ∃ g : B ⟶ C, q ≫ g = f := by sorry
