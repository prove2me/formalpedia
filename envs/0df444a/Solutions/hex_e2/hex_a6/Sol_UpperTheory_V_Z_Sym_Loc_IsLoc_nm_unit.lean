-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.IsLoc.nm_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:28:12.673228+00:00
-- url     : https://prove2.me/submissions/51e6e5f7-a7bf-4254-8317-b453754f1113

import Definitions.hex_7a.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_SqrtO
import Definitions.hex_47.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_EvenOfNorm
import Theorems.hex_47.hex_14.Thm_UpperTheory_V_Z_Sym_Loc_IsLoc_char_ne
import Theorems.hex_da.hex_d7.Thm_UpperTheory_V_Z_Sym_Loc_sqrtO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open IsLocalRing Polynomial QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ : K}
namespace UpperTheory.V.Z.Sym.Loc
namespace IsLoc
theorem _root_.solution (L : IsLoc O Δ) (ε u : Oˣ) : ∃ a b : O, a ^ 2 - ε * b ^ 2 = u := by
  haveI := L.fin
  letI := Fintype.ofFinite (ResidueField O)
  have hodd : Fintype.card (ResidueField O) % 2 = 1 := by
    have h2 := L.char_ne
    rw [Ne, FiniteField.even_card_iff_char_two] at h2
    omega
  have hε0 : residue O (ε : O) ≠ 0 := (ε.isUnit.map (residue O)).ne_zero
  have hu0 : residue O (u : O) ≠ 0 := (u.isUnit.map (residue O)).ne_zero
  obtain ⟨a', b', hroot⟩ := FiniteField.exists_root_sum_quadratic
    (f := X ^ 2 - C (residue O (u : O))) (g := C (-residue O (ε : O)) * X ^ 2)
    (degree_X_pow_sub_C (by norm_num) _) (degree_C_mul_X_pow 2 (neg_ne_zero.2 hε0)) hodd
  obtain ⟨a0, rfl⟩ := residue_surjective a'
  obtain ⟨b0, rfl⟩ := residue_surjective b'
  have hab : residue O (a0 ^ 2 - u - ε * b0 ^ 2) = 0 := by
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_sub, map_mul, map_pow] at hroot ⊢
    linear_combination hroot
  by_cases ha : residue O a0 = 0
  · have hb : IsUnit b0 := by
      rw [← residue_ne_zero_iff_isUnit]
      intro hb
      apply hu0
      simp only [map_sub, map_mul, map_pow, ha, hb] at hab
      linear_combination -hab
    obtain ⟨r, hr, -⟩ := sqrtO O K Δ L ((a0 ^ 2 - u) * ↑ε⁻¹) b0 hb (by
      rw [← residue_eq_zero_iff]
      have e1 : (a0 ^ 2 - u) * ↑ε⁻¹ - b0 ^ 2 = (a0 ^ 2 - u - ε * b0 ^ 2) * ↑ε⁻¹ := by
        have := ε.mul_inv
        linear_combination b0 ^ 2 * this
      rw [e1, map_mul, hab, zero_mul])
    refine ⟨a0, r, ?_⟩
    rw [hr]
    have := ε.mul_inv
    linear_combination (-(a0 ^ 2 - u)) * this
  · have ha' : IsUnit a0 := (residue_ne_zero_iff_isUnit a0).1 ha
    obtain ⟨r, hr, -⟩ := sqrtO O K Δ L (u + ε * b0 ^ 2) a0 ha' (by
      rw [← residue_eq_zero_iff]
      have e1 : (u : O) + ε * b0 ^ 2 - a0 ^ 2 = -(a0 ^ 2 - u - ε * b0 ^ 2) := by ring
      rw [e1, map_neg, hab, neg_zero])
    exact ⟨r, b0, by rw [hr]; ring⟩
end IsLoc
end UpperTheory.V.Z.Sym.Loc
