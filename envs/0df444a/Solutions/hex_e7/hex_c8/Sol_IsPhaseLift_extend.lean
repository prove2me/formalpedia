-- Prove2me | solution 1 for IsPhaseLift.extend
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:44.025589+00:00
-- url     : https://prove2.me/submissions/f17069ab-3e6a-4bef-b521-5cd69bf7a461

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_97.hex_d4.Thm_exists_perm_of_eigenbases

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
namespace IsPhaseLift
theorem _root_.solution {V A : ℝ → F →L[ℂ] F} {s s₂ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ s₂)
    {lam : Fin n → ℝ → ℝ} (hl : IsPhaseLift V A s lam)
    {φ : Fin n → ℝ → ℝ} (hφc : ∀ k, Continuous (φ k))
    (hφe : ∀ t ∈ Icc s s₂, ∃ e : OrthonormalBasis (Fin n) ℂ F,
      ∀ k, V t (e k) = exp (φ k t * I) • e k)
    (hφd : ∀ t ∈ Ico s s₂, ∃ u : OrthonormalBasis (Fin n) ℂ F,
      ∀ k, HasDerivWithinAt (φ k) (RCLike.re ⟪u k, A t (u k)⟫_ℂ) (Ici t) t) :
    ∃ lam' : Fin n → ℝ → ℝ, IsPhaseLift V A s₂ lam' := by
  classical
  obtain ⟨hl0, hlc, hle, hld⟩ := hl
  obtain ⟨e, he⟩ := hle s ⟨hs0, le_rfl⟩
  obtain ⟨e', he'⟩ := hφe s ⟨le_rfl, hs⟩
  obtain ⟨σ, hσ⟩ := exists_perm_of_eigenbases (V := (V s : F →ₗ[ℂ] F)) e.toBasis e'.toBasis
    (fun k => exp (lam k s * I)) (fun k => exp (φ k s * I))
    (fun k => by simpa using he k) (fun k => by simpa using he' k)
  set d : Fin n → ℝ := fun k => lam k s - φ (σ k) s with hd
  have hexpd : ∀ k, exp ((d k : ℝ) * I) = 1 := by
    intro k
    have h := hσ k
    have : ((d k : ℝ) : ℂ) * I = lam k s * I - φ (σ k) s * I := by
      simp only [d]; push_cast; ring
    rw [this, Complex.exp_sub, ← h, div_self (Complex.exp_ne_zero _)]
  set lam' : Fin n → ℝ → ℝ := fun k t => if t ≤ s then lam k t else φ (σ k) t + d k with hlam'
  have hlo : ∀ k t, t ≤ s → lam' k t = lam k t := fun k t ht => by simp [lam', ht]
  have hhi : ∀ k t, s ≤ t → lam' k t = φ (σ k) t + d k := by
    intro k t ht
    rcases ht.lt_or_eq with h | h
    · simp [lam', not_le.2 h]
    · subst h; simp [lam', d]
  refine ⟨lam', fun k => by rw [hlo k 0 hs0, hl0], fun k => ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (lam' k) (Icc 0 s) :=
      (hlc k).congr fun t ht => hlo k t ht.2
    have h2 : ContinuousOn (lam' k) (Icc s s₂) :=
      ((hφc (σ k)).add continuous_const).continuousOn.congr fun t ht => hhi k t ht.1
    have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc hs0 hs] at this
  · intro t ht
    by_cases hts : t ≤ s
    · obtain ⟨e, he⟩ := hle t ⟨ht.1, hts⟩
      exact ⟨e, fun k => by rw [hlo k t hts]; exact he k⟩
    · obtain ⟨e, he⟩ := hφe t ⟨(not_le.1 hts).le, ht.2⟩
      refine ⟨e.reindex σ.symm, fun k => ?_⟩
      rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, he, hhi k t (not_le.1 hts).le]
      push_cast
      rw [add_mul, Complex.exp_add, hexpd, mul_one]
  · intro t ht
    by_cases hts : t < s
    · obtain ⟨u, hu⟩ := hld t ⟨ht.1, hts⟩
      refine ⟨u, fun k => (hu k).congr_of_eventuallyEq ?_ (hlo k t hts.le)⟩
      filter_upwards [Icc_mem_nhdsGE hts] with τ hτ
      exact hlo k τ hτ.2
    · obtain ⟨u, hu⟩ := hφd t ⟨not_lt.1 hts, ht.2⟩
      refine ⟨u.reindex σ.symm, fun k => ?_⟩
      rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
      refine ((hu (σ k)).add_const (d k)).congr (fun τ hτ => ?_) ?_
      · exact hhi k τ ((not_lt.1 hts).trans hτ)
      · exact hhi k t (not_lt.1 hts)
end IsPhaseLift
