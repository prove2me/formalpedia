-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.twist_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:01:43.807023+00:00
-- url     : https://prove2.me/submissions/c0000d3b-fb2f-44f0-b4c8-0e800c421464

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation
import Theorems.hex_1f.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_eq_fullW_iff
import Theorems.hex_94.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_eq_fullO_iff
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
  (A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω)
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (m : Ψ ⊕ Ψ → ℕ)
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
theorem _root_.solution (F : FrameD n J₀ Ω p q) (r : Ψ × Fin (p + q)) :
    ∏ k', xb A x₀ ⟨k', F.c k'⟩ ^ bF m r k' =
      chartX x₀ F ^ wtOf m r * (if h : 0 < p ∧ p ≤ (r.2 : ℕ) + 1 then (zW A x₀ F r.1 h.1)⁻¹ else 1) *
        (if h : 0 < q ∧ (r.2 : ℕ) + 1 = p + q then (zO A x₀ F r.1 h.1)⁻¹ else 1) := by
  classical
  let G : NonPluckerBlocks (blkF Ψ p q K₀) → Ω := fun k => xb A x₀ ⟨k, F.c k⟩
  let f₁ : NonPluckerBlocks (blkF Ψ p q K₀) → Ω := fun k => if k.1.isLeft then G k ^ wtOf m r else 1
  let f₂ : NonPluckerBlocks (blkF Ψ p q K₀) → Ω := fun k =>
    if h : 0 < p ∧ p ≤ (r.2 : ℕ) + 1 then (if k = fullW r.1 h.1 then (G k)⁻¹ else 1) else 1
  let f₃ : NonPluckerBlocks (blkF Ψ p q K₀) → Ω := fun k =>
    if h : 0 < q ∧ (r.2 : ℕ) + 1 = p + q then (if k = fullO r.1 h.1 then (G k)⁻¹ else 1) else 1
  have hpt : ∀ k, G k ^ bF m r k = f₁ k * f₂ k * f₃ k := by
    rintro ⟨k₀ | t, hk⟩
    · have e2 : f₂ ⟨.inl k₀, hk⟩ = 1 := by
        show (if h : 0 < p ∧ p ≤ (r.2 : ℕ) + 1 then (if _ = fullW r.1 h.1 then _ else 1) else 1) = 1
        split_ifs with h h'
        · exact absurd (congrArg Subtype.val h') (by simp [fullW])
        · rfl
        · rfl
      have e3 : f₃ ⟨.inl k₀, hk⟩ = 1 := by
        show (if h : 0 < q ∧ (r.2 : ℕ) + 1 = p + q then (if _ = fullO r.1 h.1 then _ else 1) else 1) = 1
        split_ifs with h h'
        · exact absurd (congrArg Subtype.val h') (by simp [fullO])
        · rfl
        · rfl
      rw [e2, e3, mul_one, mul_one]
      show G _ ^ ((wtOf m r : ℕ) : ℤ) = if true = true then _ else _
      rw [zpow_natCast, if_pos rfl]
    · let c1 : Prop := t.1 = .inl r.1 ∧ (t.2 : ℕ) + 1 = p ∧ p ≤ (r.2 : ℕ) + 1
      let c2 : Prop := t.1 = .inr r.1 ∧ (t.2 : ℕ) + 1 = q ∧ (r.2 : ℕ) + 1 = p + q
      have e2 : f₂ ⟨.inr t, hk⟩ = if c1 then (G ⟨.inr t, hk⟩)⁻¹ else 1 := by
        show (if h : 0 < p ∧ p ≤ (r.2 : ℕ) + 1 then (if _ = fullW r.1 h.1 then _ else 1) else 1) = _
        by_cases h : 0 < p ∧ p ≤ (r.2 : ℕ) + 1
        · rw [dif_pos h]
          simp only [eq_fullW_iff t hk r.1 h.1, c1, h.2, and_true]
        · rw [dif_neg h, if_neg fun e => h ⟨by have := e.2.1; omega, e.2.2⟩]
      have e3 : f₃ ⟨.inr t, hk⟩ = if c2 then (G ⟨.inr t, hk⟩)⁻¹ else 1 := by
        show (if h : 0 < q ∧ (r.2 : ℕ) + 1 = p + q then (if _ = fullO r.1 h.1 then _ else 1) else 1) = _
        by_cases h : 0 < q ∧ (r.2 : ℕ) + 1 = p + q
        · rw [dif_pos h]
          simp only [eq_fullO_iff t hk r.1 h.1, c2, h.2, and_true]
        · rw [dif_neg h, if_neg fun e => h ⟨by have := e.2.1; omega, e.2.2⟩]
      have e1 : f₁ ⟨.inr t, hk⟩ = 1 := rfl
      have ht : bF m r ⟨.inr t, hk⟩ = -((if c1 then 1 else 0) + (if c2 then 1 else 0)) := rfl
      rw [e1, e2, e3, ht, one_mul]
      by_cases h1 : c1
      · have h2 : ¬ c2 := fun e => Sum.inl_ne_inr (h1.1.symm.trans e.1)
        simp [h1, h2]
      · by_cases h2 : c2
        · simp [h1, h2]
        · simp [h1, h2]
  have hinj : Function.Injective (inlB (Ψ := Ψ) (p := p) (q := q) (K₀ := K₀)) := fun a b e =>
    Sum.inl_injective (congrArg Subtype.val e)
  have e₁ : ∏ k, f₁ k = chartX x₀ F ^ wtOf m r := by
    rw [← Fintype.prod_of_injective inlB hinj (fun k₀ => G (inlB k₀) ^ wtOf m r) f₁ ?_ (fun k₀ => ?_), Finset.prod_pow]
    · rfl
    · rintro ⟨k₀ | t, hk⟩ hn
      · exact absurd ⟨k₀, rfl⟩ hn
      · rfl
    · exact (if_pos rfl).symm
  have e₂ : ∏ k, f₂ k = if h : 0 < p ∧ p ≤ (r.2 : ℕ) + 1 then (zW A x₀ F r.1 h.1)⁻¹ else 1 := by
    by_cases h : 0 < p ∧ p ≤ (r.2 : ℕ) + 1
    · simp only [f₂, dif_pos h]
      rw [Finset.prod_ite_eq' Finset.univ (fullW r.1 h.1) fun k => (G k)⁻¹, if_pos (Finset.mem_univ _)]
      rfl
    · simp only [f₂, dif_neg h, Finset.prod_const_one]
  have e₃ : ∏ k, f₃ k = if h : 0 < q ∧ (r.2 : ℕ) + 1 = p + q then (zO A x₀ F r.1 h.1)⁻¹ else 1 := by
    by_cases h : 0 < q ∧ (r.2 : ℕ) + 1 = p + q
    · simp only [f₃, dif_pos h]
      rw [Finset.prod_ite_eq' Finset.univ (fullO r.1 h.1) fun k => (G k)⁻¹, if_pos (Finset.mem_univ _)]
      rfl
    · simp only [f₃, dif_neg h, Finset.prod_const_one]
  rw [← e₁, ← e₂, ← e₃, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => hpt k
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
