-- Prove2me | solution 1 for LefebvreVariations.symmetric_group_three_realizable
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T18:06:49.641203+00:00
-- url     : https://prove2.me/submissions/fb31bfd0-d046-4b55-b21f-f8409faf3018

import Definitions.hex_f0.hex_e6.Def_InverseGalois_realizability

open Polynomial

noncomputable section

lemma s3gal_no_cube_root : ∀ b : ℚ, b ^ 3 ≠ 2 := by
  intro b hb
  have hirr : Irrational (b : ℝ) := by
    refine irrational_nrt_of_notint_nrt 3 2 (by exact_mod_cast hb) ?_ (by norm_num)
    rintro ⟨y, hy⟩
    have h3 : y ^ 3 = 2 := by
      have : ((y : ℝ)) ^ 3 = 2 := by rw [← hy]; exact_mod_cast hb
      exact_mod_cast this
    rcases le_or_gt y 1 with h | h
    · have : y ^ 3 ≤ 1 := by
        rcases le_or_gt y 0 with h0 | h0
        · nlinarith [sq_nonneg y]
        · have : y = 1 := by omega
          subst this; norm_num
      omega
    · have : (2:ℤ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) (by omega) 3
      omega
  exact hirr ⟨b, rfl⟩

lemma s3gal_irred : Irreducible (X ^ 3 - C (2 : ℚ)) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_three s3gal_no_cube_root

lemma s3gal_natDegree : (X ^ 3 - C (2 : ℚ)).natDegree = 3 := by
  rw [natDegree_X_pow_sub_C]

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

lemma s3gal_card_C : Fintype.card ((X ^ 3 - C (2 : ℚ)).rootSet ℂ) = 3 := by
  refine Eq.trans ?_ s3gal_natDegree
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup, ← Splits.natDegree_eq_card_roots, natDegree_map]
  · exact IsAlgClosed.splits _
  · exact nodup_roots ((separable_map (algebraMap ℚ ℂ)).mpr s3gal_irred.separable)

lemma s3gal_card_R : Fintype.card ((X ^ 3 - C (2 : ℚ)).rootSet ℝ) ≤ 1 := by
  rw [Fintype.card_le_one_iff]
  intro a b
  have ha := a.2
  have hb := b.2
  rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero (by norm_num) _)] at ha hb
  simp only [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_ofNat] at ha hb
  apply Subtype.ext
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective (by linarith)

lemma s3gal_bij : Function.Bijective (Gal.galActionHom (X ^ 3 - C (2 : ℚ)) ℂ) := by
  apply Gal.galActionHom_bijective_of_prime_degree' s3gal_irred
  · rw [s3gal_natDegree]; exact Nat.prime_three
  · rw [s3gal_card_C]; have := s3gal_card_R; omega
  · rw [s3gal_card_C]; omega

theorem solution : InverseGalois.IsRealizable ℚ (Equiv.Perm (Fin 3)) := by
  classical
  let e : Fin 3 ≃ (X ^ 3 - C (2 : ℚ)).rootSet ℂ := (Fintype.equivFinOfCardEq s3gal_card_C).symm
  let iso : Equiv.Perm (Fin 3) ≃* (X ^ 3 - C (2 : ℚ)).Gal :=
    e.permCongrHom.trans (MulEquiv.ofBijective (Gal.galActionHom (X ^ 3 - C (2 : ℚ)) ℂ) s3gal_bij).symm
  refine ⟨⟨⟨(X ^ 3 - C (2 : ℚ)).SplittingField, inferInstance, inferInstance, ?_, ?_⟩⟩⟩
  · exact @IsGalois.of_separable_splitting_field ℚ _ _ _ _ _
      (Polynomial.IsSplittingField.splittingField _) s3gal_irred.separable
  · exact iso
