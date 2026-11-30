-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.Uni.iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:49:38.496124+00:00
-- url     : https://prove2.me/submissions/cec5925d-cbfd-4087-9d3b-c15df9fe2eb4

import Definitions.hex_39.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_IsUnimodularCliffordLatticeStabilizer
import Definitions.hex_52.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_LatticeHomothetyOfEqUnimodular
import Theorems.hex_ca.hex_2d.Thm_UpperTheory_V_Z_Sym_Loc_CP_Uni_frame
import Theorems.hex_6c.hex_7d.Thm_UpperTheory_V_Z_Sym_Loc_CP_Bf_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
  {c t s : K} {ε : Oˣ} {β : Etau K τ}
namespace UpperTheory.V.Z.Sym.Loc.CP
namespace Uni
theorem _root_.solution (L : IsLoc O Δ) (ht : t ≠ 0) {S : Set (K × Etau K τ)} (hS : Uni O c t S) :
    IsSquare (τ ^ 2 - 4) ∨ ∃ a b : K, a ^ 2 - (τ ^ 2 - 4) * b ^ 2 = -2 * c * t := by
  obtain ⟨e, -, f, -, h, -, η, hee, -, hef, -⟩ := Uni.frame L hS
  have h2 : (2 : K) ≠ 0 := by
    have := L.two.map (algebraMap O K)
    rw [map_ofNat] at this
    exact this.ne_zero
  obtain ⟨x, ⟨p, q⟩⟩ := e
  rw [Bf_apply] at hee
  simp only [trace_def, re_mul, im_mul, re_star, im_star] at hee
  have hN : (2 * t) * (x ^ 2 * (c / (2 * t)) + (p ^ 2 + τ * p * q + q ^ 2)) = 0 := by
    field_simp
    linear_combination hee
  have hN' : x ^ 2 * (c / (2 * t)) + (p ^ 2 + τ * p * q + q ^ 2) = 0 :=
    (mul_eq_zero.mp hN).resolve_left (mul_ne_zero h2 ht)
  by_cases hx : x = 0
  · subst hx
    left
    by_cases hq : q = 0
    · exfalso
      subst hq
      have hp : p = 0 := by
        have : p ^ 2 = 0 := by linear_combination hN'
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      subst hp
      have : ((0 : K × Etau K τ)) = ((0 : K), (⟨0, 0⟩ : Etau K τ)) := rfl
      rw [← this, map_zero, LinearMap.zero_apply] at hef
      exact zero_ne_one hef
    · refine ⟨(2 * p + τ * q) / q, ?_⟩
      field_simp
      linear_combination (-4) * hN'
  · right
    refine ⟨t * (2 * p + τ * q) / x, t * q / x, ?_⟩
    field_simp
    linear_combination 2 * hee
end Uni
end UpperTheory.V.Z.Sym.Loc.CP
