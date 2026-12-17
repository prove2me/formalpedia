-- Prove2me | Theorems.hex_45.hex_b5.Thm_PositivityTheory_Xgn_TeichmullerTest_part2
-- name    : PositivityTheory.Xgn.TeichmullerTest.part2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:06:31.69423+00:00
-- url     : https://prove2.me/theorems/45b5b4c4-816d-52ab-84fd-71a8b51c818f
-- title:
--   Teichmuller Test: part2
-- statement:
--   The Teichmuller Test construction uses the part2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TeichmullerTestFunction.lean#L169-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TeichmullerTestFunction.lean#L169-L199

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

theorem PositivityTheory.Xgn.TeichmullerTest.part2 (p : ℕ) (hθp : ∀ u, θ (p • u) = 0) (m : X → X) (α : T → T) (ρ : L →ₗ[R] L)
    (hαs : ∀ x, α (s x) = s (m x)) (hπα : ∀ t, π (α t) = m (π t))
    (hder : ∀ (f : augIdeal A) u, θ u = (augIdeal A).toCotangent f → ∃ f' : augIdeal A,
      (∀ t, f'.1.1 t = f.1.1 (α t)) ∧ θ (u ∘ₗ ρ) = (augIdeal A).toCotangent f')
    (z x : C) (hev : ∀ u, ev (u ∘ₗ ρ) = z • ev u) (c : RC) (hc : x = z + c * p)
    (g : X → C) (w : Fin r → C) (h : (g, w) ∈ TH RC κ A s π θ ev) :
    ((fun y => g (m y)), x • w) ∈ TH RC κ A s π θ ev := by sorry
