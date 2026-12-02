-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.RB.span_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:41:43.09534+00:00
-- url     : https://prove2.me/submissions/7c38ea0a-5c79-4a48-85f7-5176c6b21668

import Definitions.hex_90.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_IndepOfFlag
import Definitions.hex_0b.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SpanFlag
import Theorems.hex_a0.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_decomp
import Theorems.hex_fe.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_exists_coeffs
import Theorems.hex_8a.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_phi_smul
import Theorems.hex_5e.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_phi_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.H1.RB
open Finset InnerProductSpace Submodule Module ReciprocityTheory.ReducedBases.T2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace ReciprocityTheory.ChartRestriction.G.H1.RB
theorem _root_.solution {d : ℕ} (u : Fin d → E) (hu : LinearIndependent ℝ u) (X : Submodule ℤ E)
    (b : Fin d → E) (hbX : ∀ k, b k ∈ X) (hbV : ∀ k : Fin d, b k ∈ V u (k.val + 1))
    (hb0 : ∀ k, 0 < phi u k (b k)) (hb1 : ∀ k, phi u k (b k) ≤ 1)
    (hbmin : ∀ k : Fin d, ∀ x ∈ X, x ∈ V u (k.val + 1) → 0 < phi u k x → phi u k x ≤ 1 →
      phi u k (b k) ≤ phi u k x) :
    ∀ n ≤ d, ∀ x ∈ X, x ∈ V u n → x ∈ span ℤ (Set.range b) := by
  intro n
  induction n with
  | zero =>
    intro _ x _ hx
    obtain ⟨c, hc, rfl⟩ := exists_coeffs u hx
    have hc0 : ∀ l, c l = 0 := fun l => hc l (Nat.zero_le _)
    simp [hc0]
  | succ n ih =>
    intro hn x hxX hxV
    have hkV : x ∈ V u ((⟨n, by omega⟩ : Fin d).val + 1) := hxV
    have htpos : 0 < phi u ⟨n, by omega⟩ (b ⟨n, by omega⟩) := hb0 _
    obtain ⟨q, hq⟩ : ∃ q : ℤ, q = ⌊phi u ⟨n, by omega⟩ x / phi u ⟨n, by omega⟩ (b ⟨n, by omega⟩)⌋ :=
      ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : E, y = x - (q : ℝ) • b ⟨n, by omega⟩ := ⟨_, rfl⟩
    have hyX : y ∈ X := by
      rw [hy, Int.cast_smul_eq_zsmul]
      exact X.sub_mem hxX (X.smul_mem q (hbX _))
    have hyV : y ∈ V u ((⟨n, by omega⟩ : Fin d).val + 1) := by
      rw [hy]
      exact Submodule.sub_mem _ hkV (Submodule.smul_mem _ _ (hbV _))
    have hyphi : phi u ⟨n, by omega⟩ y =
        phi u ⟨n, by omega⟩ x - q * phi u ⟨n, by omega⟩ (b ⟨n, by omega⟩) := by
      rw [hy, phi_sub, phi_smul]
    have hlo : 0 ≤ phi u ⟨n, by omega⟩ y := by
      rw [hyphi]
      have h1 := Int.floor_le (phi u ⟨n, by omega⟩ x / phi u ⟨n, by omega⟩ (b ⟨n, by omega⟩))
      rw [← hq] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 htpos.le
      rw [div_mul_cancel₀ _ htpos.ne'] at h2
      linarith
    have hhi : phi u ⟨n, by omega⟩ y < phi u ⟨n, by omega⟩ (b ⟨n, by omega⟩) := by
      rw [hyphi]
      have h1 := Int.lt_floor_add_one
        (phi u ⟨n, by omega⟩ x / phi u ⟨n, by omega⟩ (b ⟨n, by omega⟩))
      rw [← hq] at h1
      have h2 := mul_lt_mul_of_pos_right h1 htpos
      rw [div_mul_cancel₀ _ htpos.ne'] at h2
      linarith
    have hy0 : phi u ⟨n, by omega⟩ y = 0 := by
      by_contra hne
      have hpos : 0 < phi u ⟨n, by omega⟩ y := lt_of_le_of_ne hlo (Ne.symm hne)
      have h3 := hbmin _ y hyX hyV hpos (hhi.le.trans (hb1 _))
      linarith
    have hyVn : y ∈ V u n := by
      have h4 := decomp u ⟨n, by omega⟩ hu hyV
      rwa [hy0, zero_smul, sub_zero] at h4
    have hyspan := ih (by omega) y hyX hyVn
    have hxy : x = y + q • b ⟨n, by omega⟩ := by
      rw [hy, Int.cast_smul_eq_zsmul]
      abel
    rw [hxy]
    exact (span ℤ (Set.range b)).add_mem hyspan
      ((span ℤ (Set.range b)).smul_mem q (subset_span ⟨_, rfl⟩))
end ReciprocityTheory.ChartRestriction.G.H1.RB
