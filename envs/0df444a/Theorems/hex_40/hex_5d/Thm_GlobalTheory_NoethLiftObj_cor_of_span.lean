-- Prove2me | Theorems.hex_40.hex_5d.Thm_GlobalTheory_NoethLiftObj_cor_of_span
-- name    : GlobalTheory.NoethLiftObj.cor_of_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:04:24.977249+00:00
-- url     : https://prove2.me/theorems/405d61ac-551f-5606-b2bf-ee260dba63f8
-- title:
--   Noeth Lift Obj: cor of span
-- statement:
--   The Noeth Lift Obj construction uses the cor of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrothendieckMessingLiftOfNoetherianCase.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrothendieckMessingLiftOfNoetherianCase.lean#L40-L48

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsToFinitelyGeneratedSubringStatement
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_1d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftOfNoetherianCase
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
open Module
variable {S R S₀ R₀ : Type} [CommRing S] [CommRing R] [CommRing S₀] [CommRing R₀]
  {P P' P₀ P₀' : Type*} [AddCommGroup P] [Module S P] [AddCommGroup P'] [Module R P']
  [AddCommGroup P₀] [Module S₀ P₀] [AddCommGroup P₀'] [Module R₀ P₀']

theorem GlobalTheory.NoethLiftObj.cor_of_span {σ : S →+* R} {Λ : Type*} {v : Λ → P} (hv : Submodule.span S (Set.range v) = ⊤)
    (f : P →ₛₗ[σ] P') {x : Dual S P} {x' : Dual R P'} (h : ∀ c, x' (f (v c)) = σ (x (v c))) (c : P) :
    x' (f c) = σ (x c) := by sorry
