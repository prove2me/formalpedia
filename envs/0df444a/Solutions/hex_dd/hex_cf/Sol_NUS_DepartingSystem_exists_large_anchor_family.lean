-- Prove2me | solution 1 for NUS.DepartingSystem.exists_large_anchor_family
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:37:34.438508+00:00
-- url     : https://prove2.me/submissions/65f26382-2637-463c-bdd9-3c455ee75f17

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_d4.hex_08.Thm_NUS_DepartingSystem_exists_easy_anchor_family
import Theorems.hex_ee.hex_87.Thm_NUS_DepartingSystem_exists_proper_anchor_family

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace DepartingSystem
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {V : Type*}
    [Fintype V] [DecidableEq V] {B : LiveBlocks n V}
    (D : DepartingSystem P B) (i : V) (hm : 16 ≤ Fintype.card V)
    (hlarge : Fintype.card V ≤ 8 * (D.easyLabels i).card ∨
      Fintype.card V ≤ 8 * (D.properTypes i).card) :
    ∃ F : Finset (Configuration V),
      (1 / 8 : ℝ) * Fintype.card V ≤ F.card ∧
      Set.InjOn Configuration.j (F : Set (Configuration V)) ∧
      Set.InjOn Configuration.τ (F : Set (Configuration V)) ∧
      ∀ (T : Finset V) (c : Configuration V), c ∈ F → Hits T c →
        D.SampleCoversAnchor i T := by
  classical
  rcases hlarge with heasy | hproper
  · have h2 : 2 ≤ (D.easyLabels i).card := by omega
    obtain ⟨F, hcard, hj, hτ, hhit⟩ := D.exists_easy_anchor_family i h2
    refine ⟨F, ?_, hj, hτ, ?_⟩
    · rw [hcard]
      have he : (Fintype.card V : ℝ) ≤ 8 * ((D.easyLabels i).card : ℝ) := by
        exact_mod_cast heasy
      norm_num at ⊢
      linarith
    · intro T c hc hh
      exact Or.inl (hhit T c hc hh)
  · obtain ⟨F, hcard, hj, hτ, hhit⟩ := D.exists_proper_anchor_family i
    refine ⟨F, ?_, hj, hτ, ?_⟩
    · rw [hcard]
      have hp : (Fintype.card V : ℝ) ≤ 8 * ((D.properTypes i).card : ℝ) := by
        exact_mod_cast hproper
      norm_num at ⊢
      linarith
    · intro T c hc hh
      exact Or.inr (hhit T c hc hh)
end DepartingSystem
end NUS
