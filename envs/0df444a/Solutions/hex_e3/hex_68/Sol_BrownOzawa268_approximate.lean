-- Prove2me | solution 1 for BrownOzawa268.approximate
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:44.396839+00:00
-- url     : https://prove2.me/submissions/e6a713f0-94ad-4041-81ef-95d452bd9c5d

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Definitions.hex_8e.hex_68.Def_BrownOzawa_BrownOzawa268
import Theorems.hex_4f.hex_c2.Thm_BrownOzawa268_positive

section
noncomputable section
namespace BrownOzawa268
open scoped ComplexOrder Matrix Classical
open Finset Filter Topology
variable {G : Type*} [Group G]

@[simp] lemma mem_tr (x g : G) (F : Finset G) :
    x ∈ tr g F ↔ g⁻¹ * x ∈ F := mem_map_equiv

theorem normalized {F : Finset G} (h : F.Nonempty) : overlap F 1 = 1 := by
  have e : tr 1 F = F := by ext; simp
  simp [overlap, e, h.card_pos.ne']

theorem finite_support (F : Finset G) : (Function.support (overlap F)).Finite := by
  apply ((F ×ˢ F).finite_toSet.image (fun z => z.1 * z.2⁻¹)).subset
  intro g hg
  have hn : (F ∩ tr g F).Nonempty := by
    by_contra ht
    exact hg (by simp [overlap, not_nonempty_iff_eq_empty.mp ht])
  obtain ⟨x, hx⟩ := hn
  obtain ⟨ha, hb⟩ := mem_inter.mp hx
  exact ⟨(x, g⁻¹ * x), mem_product.mpr ⟨ha, (mem_tr _ _ _).mp hb⟩, by simp⟩

theorem error_formula {F : Finset G} (h : F.Nonempty) (g : G) :
    dist (overlap F g) 1 = ((F \ tr g F).card : ℝ) / F.card := by
  have hp : (0 : ℝ) < F.card := by exact_mod_cast h.card_pos
  have he : ((F \ tr g F).card : ℝ) + (F ∩ tr g F).card = F.card := by
    exact_mod_cast card_sdiff_add_card_inter F (tr g F)
  have hc : 1 - ((F ∩ tr g F).card : ℝ) / F.card =
      ((F \ tr g F).card : ℝ) / F.card := by
    rw [sub_eq_iff_eq_add, ← add_div, he, div_self hp.ne']
  rw [dist_comm, dist_eq_norm, overlap, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, hc, Real.norm_of_nonneg (by positivity)]

end BrownOzawa268

end

open BrownOzawa268
open scoped ComplexOrder Matrix Classical
open Finset Filter Topology
variable {G : Type*} [Group G]
theorem solution (h : Folner G) (E : Finset G) {ε : ℝ} (he : 0 < ε) :
    ∃ u : G → ℂ, u 1 = 1 ∧ (Function.support u).Finite ∧ PositiveDefinite u ∧
      ∀ g ∈ E, dist (u g) 1 < ε := by
  obtain ⟨F, hn, hf⟩ := h E ε he
  refine ⟨overlap F, normalized hn, finite_support F, positive F, fun g hg => ?_⟩
  rw [error_formula hn]
  exact (div_lt_iff₀ (by exact_mod_cast hn.card_pos : (0 : ℝ) < F.card)).mpr (hf g hg)
