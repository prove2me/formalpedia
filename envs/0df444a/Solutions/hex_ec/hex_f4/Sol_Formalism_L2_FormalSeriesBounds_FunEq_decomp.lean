-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:49:27.305515+00:00
-- url     : https://prove2.me/submissions/ee4f1f4d-d0f2-4991-917b-8ff948b7e25a

import Definitions.hex_8a.hex_e6.Def_Formalism_LocalToGlobal_CharacterGerms_PderivTripleMultiplicationMaximal
import Definitions.hex_39.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_IteratePderivTripleMultiplication
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_68.hex_75.Thm_Formalism_L2_FormalSeriesBounds_FunEq_coeff_free
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FunEq
theorem _root_.solution {f : PS C 3 dd} (h1 : ev (rz 2) f = 1) : f = 1 + ∑ k, X ((0 : Fin 3), k) * Tk f k := by
  classical
  ext p
  rw [map_add, MvPowerSeries.coeff_one, map_sum]
  have hX : ∀ k, coeff p (X ((0 : Fin 3), k) * Tk f k) =
      if Finsupp.single ((0 : Fin 3), k) 1 ≤ p then
        coeff (p - Finsupp.single ((0 : Fin 3), k) 1) (Tk f k) else 0 := by
    intro k
    rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, one_mul]
  simp only [hX]
  by_cases hfree : ∀ j, p ((0 : Fin 3), j) = 0
  · rw [coeff_free h1 hfree, Finset.sum_eq_zero, add_zero]
    intro k _
    rw [if_neg]
    rw [Finsupp.single_le_iff, hfree k]
    omega
  · push_neg at hfree
    set S := Finset.univ.filter (fun j : Fin dd => p ((0 : Fin 3), j) ≠ 0) with hSdef
    have hS : S.Nonempty := by
      obtain ⟨j, hj⟩ := hfree
      exact ⟨j, by simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj⟩
    set k0 := S.min' hS with hk0
    have hk0S : k0 ∈ S := S.min'_mem hS
    have hk0p : p ((0 : Fin 3), k0) ≠ 0 := by
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hk0S
      exact hk0S
    have hmin : ∀ j, j < k0 → p ((0 : Fin 3), j) = 0 := by
      intro j hj
      by_contra hne
      have hjS : j ∈ S := by
        simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hne
      exact absurd hj (not_lt.mpr (S.min'_le j hjS))
    have hp0 : p ≠ 0 := by
      intro h
      apply hk0p
      rw [h]
      rfl
    have hle0 : Finsupp.single ((0 : Fin 3), k0) 1 ≤ p := by
      rw [Finsupp.single_le_iff]
      omega
    rw [if_neg hp0, zero_add, Finset.sum_eq_single k0]
    · rw [if_pos hle0]
      show coeff p f = (if (∀ j : Fin dd, j < k0 →
          (p - Finsupp.single ((0 : Fin 3), k0) 1 : Fin 3 × Fin dd →₀ ℕ) ((0 : Fin 3), j) = 0) then
          coeff (p - Finsupp.single ((0 : Fin 3), k0) 1 + Finsupp.single ((0 : Fin 3), k0) 1) f else 0)
      rw [if_pos, tsub_add_cancel_of_le hle0]
      intro j hj
      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg, hmin j hj]
      all_goals first
        | rfl
        | (intro h
           simp only [Prod.mk.injEq, true_and] at h
           subst h
           exact lt_irrefl _ hj)
    · intro k _ hk
      by_cases hle : Finsupp.single ((0 : Fin 3), k) 1 ≤ p
      · rw [if_pos hle]
        show (if (∀ j : Fin dd, j < k →
            (p - Finsupp.single ((0 : Fin 3), k) 1 : Fin 3 × Fin dd →₀ ℕ) ((0 : Fin 3), j) = 0) then
            coeff (p - Finsupp.single ((0 : Fin 3), k) 1 + Finsupp.single ((0 : Fin 3), k) 1) f else 0) = 0
        rw [if_neg]
        intro hall
        have hkS : k ∈ S := by
          simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Finsupp.single_le_iff] at hle
          omega
        have hk0k : k0 < k := lt_of_le_of_ne (S.min'_le k hkS) (Ne.symm hk)
        have h2 := hall k0 hk0k
        rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg] at h2
        · exact hk0p (by omega)
        · intro h
          simp only [Prod.mk.injEq, true_and] at h
          exact hk h
      · rw [if_neg hle]
    · intro h
      exact absurd (Finset.mem_univ k0) h
end Formalism.L2.FormalSeriesBounds.FunEq
