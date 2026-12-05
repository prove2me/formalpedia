-- Prove2me | solution 1 for GlobalTheory.TorFin.WordSpan.exists_wop_of_mem_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:12:39.329483+00:00
-- url     : https://prove2.me/submissions/14059b7b-882a-4b31-8e82-6a178cf3baab

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingAlgebraLineWords
import Theorems.hex_26.hex_49.Thm_GlobalTheory_TorFin_WordSpan_adjoin_le_span
import Theorems.hex_80.hex_03.Thm_GlobalTheory_TorFin_WordSpan_prod_apply
import Theorems.hex_e3.hex_c5.Thm_GlobalTheory_TorFin_WordSpan_wop_add
import Theorems.hex_c4.hex_bf.Thm_GlobalTheory_TorFin_WordSpan_wop_single
import Theorems.hex_f8.hex_8b.Thm_GlobalTheory_TorFin_WordSpan_wop_smul
import Theorems.hex_43.hex_50.Thm_GlobalTheory_TorFin_WordSpan_wop_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.WordSpan
variable {n : ℕ} {G : Type} [Group G]
theorem solution : ∀ (n : ℕ) (G : Type) [Group G] (J : Matrix (Fin n) (Fin n) ℂ) (s : Matrix (Fin n) (Fin n) ℂ → G), Jᴴ = J → IsUnit J.det → IsMulOn J s → ∀ ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (smLoc J s), IsRightDer J s ρ → ∀ T ∈ Algebra.adjoin ℂ (Set.range ρ), ∃ z : List (ℝ → G) →₀ ℂ, (∀ l ∈ z.support, ∀ γ ∈ l, ∃ Z, IsSkew J Z ∧ γ = lineOf s Z) ∧ ∀ f : smLoc J s, (T f).1 = wop z f.1 := by
  intro n G _ J s hJ hdet hs ρ hρ T hT
  classical
  have hS := adjoin_le_span hJ hdet ρ T hT
  clear hT
  induction hS using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, rfl⟩ := hx
    refine ⟨Finsupp.single (L.map (lineOf s)) 1, ?_, ?_⟩
    · intro l hl γ hγ
      have hl' : l = L.map (lineOf s) := by
        by_contra hne
        simp [Finsupp.single_apply, Ne.symm hne] at hl
        exact hne hl
      subst hl'
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hγ
      exact ⟨Z, hL Z hZ, rfl⟩
    · intro f
      rw [prod_apply hs hρ L hL f, wop_single]
  | zero =>
    exact ⟨0, by simp, fun f => by rw [wop_zero]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, hz, hzf⟩ := hx
    obtain ⟨z', hz', hzf'⟩ := hy
    refine ⟨z + z', ?_, ?_⟩
    · intro l hl
      rcases Finset.mem_union.mp (Finsupp.support_add hl) with h | h
      · exact hz l h
      · exact hz' l h
    · intro f
      rw [wop_add, ← hzf, ← hzf']
      rfl
  | smul c x _ hx =>
    obtain ⟨z, hz, hzf⟩ := hx
    refine ⟨c • z, fun l hl => hz l (Finsupp.support_smul hl), ?_⟩
    intro f
    rw [wop_smul, ← hzf]
    rfl
