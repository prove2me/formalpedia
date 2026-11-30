-- Prove2me | Theorems.hex_2f.hex_68.Thm_PositivityTheory_Xgn_TestGroupPoint_core
-- name    : PositivityTheory.Xgn.TestGroupPoint.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:59:24.918234+00:00
-- url     : https://prove2.me/theorems/2f686f60-bc47-59cd-87bf-c17e0c803cba
-- title:
--   Test Group Point: core
-- statement:
--   The Test Group Point construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValLeOfMem.lean#L143-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValLeOfMem.lean#L143-L311

import Mathlib
import Definitions.hex_61.hex_89.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MulMemPInt
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR PositivityTheory.HtPt.Ra
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal}
  {R : Type} [CommRing R] [Algebra R C] {I : Type} [Fintype I] [DecidableEq I]

theorem PositivityTheory.Xgn.TestGroupPoint.core (hv : v.Integers R) (hp : v (p : C) < 1) (hp2 : p ≠ 2) (AA : HopfOrder (C := C) R (I → ZMod p))
    {g : ℕ} (hcard : Fintype.card I = g + g)
    {cA cN : NNReal} (hA : HasLen v R (AFQuot p AA.carrier) cA) (hN : HasColen R v AA.carrier cN)
    (heq : cA ^ (Fintype.card (I → ZMod p) * (p - 1)) = cN ^ 2) (hcA : cA ^ (p - 1) ≤ v (p : C) ^ g)
    {ζ : C} (hζ : IsPrimitiveRoot ζ p) (ε : Matrix I I (ZMod p))
    (hK : (fun z : (I → ZMod p) × (I → ZMod p) => ζ ^ (z.1 ⬝ᵥ ε *ᵥ z.2).val) ∈ tens AA.carrier AA.carrier)
    (Dv : AA.carrier →ₗ[R] (Fin g → R ⧸ Ideal.span {(p : R)})) (hD : IsDerAt0 _ Dv) (hsurj : Function.Surjective Dv)
    (Hm : Matrix (Fin g) I R) (Eg Ei : Matrix I I R)
    (hEt : Egᵀ = -Eg) (hEi : Ei * Eg = 1) (hiso : Hm * Ei * Hmᵀ = 0)
    (hE : ∀ m m', Eg m m' - ((ε m m').val : R) ∈ Ideal.span {(p : R)})
    (hχ : ∀ (x : I → ZMod p) (f : AA.carrier), (∀ z, f.1 z = ζ ^ (x ⬝ᵥ ε *ᵥ z).val) →
      Dv f = fun k => Ideal.Quotient.mk _ (∑ m, Hm k m * ((x m).val : R))) :
    ∃ c : R, v (algebraMap R C c) ^ (p - 1) = v (p : C) ∧ (∀ l, c • l ∈ afLat p AA.carrier) ∧
      (∀ k, Hm k ∈ afLat p AA.carrier) ∧
      (∀ y, y ᵥ* Eg ∈ afLat p AA.carrier → ∃ u, Hm *ᵥ y = c • u) ∧
      (∀ u : Fin g → R, ∃ (y : I → R) (u' : Fin g → R), y ᵥ* Eg ∈ afLat p AA.carrier ∧ Hm *ᵥ y = c • u + (p : R) • u') ∧
      ∀ u : Fin g → R, ∃ x : I → C, (∀ l ∈ afLat p AA.carrier, v (∑ j, algebraMap R C (l j) * x j) ≤ 1) ∧
        Hm.map (algebraMap R C) *ᵥ x = fun k => algebraMap R C (u k) := by sorry
