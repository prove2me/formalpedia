-- Prove2me | Theorems.hex_17.hex_0d.Thm_PositivityTheory_Xgn_TeichmullerTest_part3
-- name    : PositivityTheory.Xgn.TeichmullerTest.part3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:01:15.825965+00:00
-- url     : https://prove2.me/theorems/170dd082-25f6-5021-8d2f-125ec4eb778e
-- title:
--   Teichmuller Test: part3
-- statement:
--   The Teichmuller Test construction uses the part3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TeichmullerTestFunction.lean#L225-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TeichmullerTestFunction.lean#L225-L279

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHoldsStatement
import Definitions.hex_eb.hex_4b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAtOneCompOfIsDiffOf
import Definitions.hex_a0.hex_9a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FunctionFamilyIdempotent
import Definitions.hex_92.hex_cb.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FunctionFamilyChartFacts
import Definitions.hex_f3.hex_d7.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestCharacterExists
import Definitions.hex_75.hex_75.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TeichmullerTestFunction
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TeichmullerTest
variable {R : Type} [CommRing R] {O C : Type} [CommRing O] [Field C] [Algebra O C] (RC : Subalgebra O C)
  (κ : R →+* C) {T : Type} [CommGroup T] (A : Subalgebra R (T → R)) {X : Type} [AddCommGroup X]
  (s : X → T) (π : T → X) {L : Type} [AddCommGroup L] [Module R L] (θ : Module.Dual R L →ₗ[R] omega A)
  {r : ℕ} (ev : Module.Dual R L →+ (Fin r → C))
variable {RC κ A s π θ ev}

theorem PositivityTheory.Xgn.TeichmullerTest.part3 [Module.Finite R L] [Module.Projective R L] (hκ : ∀ a, κ a ∈ RC) (hs0 : s 0 = 1)
    {Ix : Type} [Fintype Ix] (m : Ix → X → X) (α : Ix → T → T)
    (ρ : Ix → L →ₗ[R] L) (hαs : ∀ k x, α k (s x) = s (m k x))
    (hder : ∀ k (f : augIdeal A) u, θ u = (augIdeal A).toCotangent f → ∃ f' : augIdeal A,
      (∀ t, f'.1.1 t = f.1.1 (α k t)) ∧ θ (u ∘ₗ ρ k) = (augIdeal A).toCotangent f')
    (y : Ix → R) (hv : ∀ v : L, ∃ a : Fin r → C, ∀ u : Module.Dual R L,
      κ (u (∑ k, y k • ρ k v)) = ∑ j, a j * ev u j)
    (x : Ix → RC) (c : RC) (hc : c * ∑ k, (⟨κ (y k), hκ _⟩ : RC) * x k = 1)
    (g : X → C) (hg : ∀ k z, g (m k z) = x k * g z) (h : (g, 0) ∈ TH RC κ A s π θ ev) :
    g ∈ ReciprocityTheory.PGsh.Up.sqIdeal (ReciprocityTheory.PGsh.L2.augIdeal (WW RC κ A s)) := by sorry
