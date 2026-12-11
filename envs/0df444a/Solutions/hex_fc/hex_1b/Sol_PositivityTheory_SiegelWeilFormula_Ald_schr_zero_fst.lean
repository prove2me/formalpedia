-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.schr_zero_fst
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T22:25:35.472293+00:00
-- url     : https://prove2.me/submissions/ef996bc0-84de-4fdd-bdf4-31a693e28ded

import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff

set_option autoImplicit false

open NumberField
open scoped Matrix

noncomputable section

variable {F : Type} [Field F] [NumberField F]

local notation "AF" => AdeleRing (𝓞 F) F

local instance : Invertible (2 : AF) :=
  letI : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  (Invertible.map (algebraMap F AF) (2 : F)).copy 2 (map_ofNat _ 2).symm

theorem solution {κ : Type} [Fintype κ] (ψ : AddChar AF ℂ) (v : κ → AF)
    (Ψ : (κ → AF) → ℂ) :
    GlobalTheory.WeilM.schr ψ (0, v) Ψ = fun x => ψ (x ⬝ᵥ v) * Ψ x := by
  funext x
  simp only [GlobalTheory.WeilM.schr, zero_dotProduct, mul_zero, add_zero]
