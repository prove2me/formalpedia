-- Prove2me | Theorems.hex_1f.hex_98.Thm_GlobalTheory_NoethLiftObj_exists_noeth_model
-- name    : GlobalTheory.NoethLiftObj.exists_noeth_model
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:38:40.367675+00:00
-- url     : https://prove2.me/theorems/1f988046-b9a6-5ae7-9277-171b7b48b656
-- title:
--   Noeth Lift Obj: exists noeth model
-- statement:
--   The Noeth Lift Obj construction uses the exists noeth model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrothendieckMessingLiftOfNoetherianCase.lean#L215-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrothendieckMessingLiftOfNoetherianCase.lean#L215-L238

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsToFinitelyGeneratedSubringStatement
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_1d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftOfNoetherianCase
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull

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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published
  GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.NoethLiftObj

theorem GlobalTheory.NoethLiftObj.exists_noeth_model (P : AbelianDeRham) {R : Type} [CommRing R] {g : ℕ} (A : Over (Sp R)) [GrpObj A]
    (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom) (e : HdR A →ₗ[R] HdR A) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsNoetherianRing S) (σ : S →+* R) (B : Over (Sp S)) (_ : GrpObj B)
      (φ : A.left ⟶ B.left) (h : IsGrpPullback A B (spMap σ) φ) (e₁ : HdR B →ₗ[S] HdR B),
      Function.Injective σ ∧ IsAbelianScheme B ∧ SmoothOfRelativeDimension g B.hom ∧
      ∀ (x : HdR B) (x' : HdR A), (∀ c, x' ((redMor h).pull c) = σ (x c)) →
        ∀ c, e x' ((redMor h).pull c) = σ (e₁ x c) := by sorry
