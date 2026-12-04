-- Prove2me | solution 1 for FiniteEnergyPlane.existsUnique_integralCurve_of_lipschitzWith_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T22:42:13.090758+00:00
-- url     : https://prove2.me/submissions/2bbbb44c-8b15-4f23-b4c6-1e3c4892a753

import Mathlib.Analysis.ODE.ExistUnique



namespace FiniteEnergyPlane

open Set Filter Topology
open scoped NNReal

/-- A bounded, globally Lipschitz vector field `f` on a real Banach space has, through every point
`x`, exactly one integral curve defined on all of `ℝ` with value `x` at time `0`. -/
theorem existsUnique_integralCurve_of_lipschitzWith_of_bounded_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {L : ℝ≥0}
    (hL : LipschitzWith L f) {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) (x : E) :
    ∃! γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (f (γ t)) t := by
  classical
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  have hex : ∀ r : ℝ, ∃ γ : ℝ → E, γ 0 = x ∧
      ∀ t ∈ Ioo (-r) r, HasDerivAt γ (f (γ t)) t := by
    intro r
    by_cases hr : 0 < r
    · let tI : Icc (-r) r := ⟨0, by constructor <;> linarith⟩
      let R : ℝ≥0 := ⟨B * r + 1, by positivity⟩
      have hpl : IsPicardLindelof (fun _ => f) tI x R 0 ⟨B, hB0⟩ L :=
        { lipschitzOnWith := fun _ _ => hL.lipschitzOnWith
          continuousOn := fun _ _ => continuousOn_const
          norm_le := fun _ _ y _ => hB y
          mul_max_le := by
            change B * max (r - 0) (0 - (-r)) ≤ (B * r + 1) - 0
            simp only [sub_zero, zero_sub, neg_neg, max_self]
            linarith }
      obtain ⟨γ, hγ0, hγ⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      refine ⟨γ, hγ0, ?_⟩
      intro t ht
      exact (hγ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    · refine ⟨fun _ => x, rfl, ?_⟩
      intro t ht
      exfalso
      linarith [ht.1, ht.2]
  choose γ hγ0 hγ using hex
  let ψ : ℝ → E := fun t => γ (|t| + 1) t
  have huniq : ∀ (η₁ η₂ : ℝ → E) (S : ℝ), 0 < S →
      (∀ s ∈ Ioo (-S) S, HasDerivAt η₁ (f (η₁ s)) s) →
      (∀ s ∈ Ioo (-S) S, HasDerivAt η₂ (f (η₂ s)) s) → η₁ 0 = η₂ 0 →
      EqOn η₁ η₂ (Ioo (-S) S) := by
    intro η₁ η₂ S hS h1 h2 h0
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => Set.univ)
      (fun _ _ => hL.lipschitzOnWith)
      (show (0 : ℝ) ∈ Ioo (-S) S from ⟨by linarith, hS⟩)
      (fun s hs => ⟨h1 s hs, trivial⟩) (fun s hs => ⟨h2 s hs, trivial⟩) h0
  have heq : ∀ R > (0 : ℝ), EqOn ψ (γ R) (Ioo (-R) R) := by
    intro R hR t ht
    let Q := |t| + 1
    have hQ : 0 < Q := by positivity
    let S := min Q R
    have hS : 0 < S := lt_min hQ hR
    have hsQ : S ≤ Q := min_le_left _ _
    have hsR : S ≤ R := min_le_right _ _
    have hts : t ∈ Ioo (-S) S := by
      have htr : |t| < R := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have htq : |t| < Q := by simp only [Q]; linarith
      have hh : |t| < S := lt_min htq htr
      constructor <;> linarith [(abs_lt.mp hh).1, (abs_lt.mp hh).2]
    exact huniq (γ Q) (γ R) S hS
      (fun s hs => hγ Q s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (fun s hs => hγ R s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (by rw [hγ0 Q, hγ0 R]) hts
  refine ⟨ψ, ⟨hγ0 _, ?_⟩, ?_⟩
  · intro t
    let R := |t| + 1
    have hR : 0 < R := by positivity
    have ht : t ∈ Ioo (-R) R := by
      have hh : |t| < R := by simp only [R]; linarith
      constructor <;> linarith [(abs_lt.mp hh).1, (abs_lt.mp hh).2]
    have hev : ψ =ᶠ[𝓝 t] γ R := Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) (heq R hR)
    rw [heq R hR ht]
    exact (hγ R t ht).congr_of_eventuallyEq hev
  · rintro η ⟨hη0, hη⟩
    funext t
    let R := |t| + 1
    have hR : 0 < R := by positivity
    have ht : t ∈ Ioo (-R) R := by
      have hh : |t| < R := by simp only [R]; linarith
      constructor <;> linarith [(abs_lt.mp hh).1, (abs_lt.mp hh).2]
    have h1 := huniq η (γ R) R hR (fun s _ => hη s) (fun s hs => hγ R s hs)
      (hη0.trans (hγ0 R).symm) ht
    rw [h1, heq R hR ht]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Set Filter Topology
open scoped NNReal

theorem solution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {L : ℝ≥0}
    (hL : LipschitzWith L f) {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) (x : E) :
    ∃! γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (f (γ t)) t :=
  existsUnique_integralCurve_of_lipschitzWith_of_bounded_aux hL hB x
