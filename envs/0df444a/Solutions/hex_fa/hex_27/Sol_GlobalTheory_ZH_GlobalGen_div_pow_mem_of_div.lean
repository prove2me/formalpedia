-- Prove2me | solution 1 for GlobalTheory.ZH.GlobalGen.div_pow_mem_of_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:55:01.029994+00:00
-- url     : https://prove2.me/submissions/cc32c069-4065-4985-ba9b-eceb7585b70a

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GlobalGen
open DualLattice RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {J : Type} [Fintype J] [DecidableEq J]
  (EE : M.Lat J) {Γ : Type} (t : Γ → Ω)
variable {t}
omit [Fintype J] [DecidableEq J]
namespace GlobalTheory.ZH.GlobalGen
theorem _root_.solution {z : M.Z} {N : Submodule (M.O z) (J → Ω)} {x y : Γ} (hx : M.Div t x z) (hy : t y ≠ 0)
    {a : ℕ} {g : J → Ω} (h : (fun j => g j / t y ^ a) ∈ N) : (fun j => g j / t x ^ a) ∈ N := by
  have e : (fun j => g j / t x ^ a) = (⟨t y / t x, hx.2 y⟩ ^ a : M.O z) • fun j => g j / t y ^ a := by
    funext j
    have := hx.1
    simp only [Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul, SubmonoidClass.coe_pow, div_pow]
    field_simp
  rw [e]
  exact N.smul_mem _ h
end GlobalTheory.ZH.GlobalGen
