-- Prove2me | solution 1 for GlobalTheory.frame_orthogonal_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:44:35.810878+00:00
-- url     : https://prove2.me/submissions/d5ba9859-8387-480c-8328-50d2481acbfa

import Definitions.hex_be.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameComplementChangeOfBasis
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
open GlobalTheory
theorem _root_.solution {N r k : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    {e f : Fin r → Fin N → ℂ} {z : Fin N → ℂ} {w : Fin k → Fin N → ℂ}
    (hN : N = 2 * r + k + 1) (hH : Hᴴ = H)
    (hee : ∀ a b, star (e a) ⬝ᵥ (H *ᵥ e b) = 0) (hff : ∀ a b, star (f a) ⬝ᵥ (H *ᵥ f b) = 0)
    (hef : ∀ a b, star (e a) ⬝ᵥ (H *ᵥ f b) = if a = b then 1 else 0)
    (hz : ∀ a, star (e a) ⬝ᵥ (H *ᵥ z) = 0 ∧ star (f a) ⬝ᵥ (H *ᵥ z) = 0)
    (hzz : star z ⬝ᵥ (H *ᵥ z) ≠ 0)
    (hww : ∀ a b, star (w a) ⬝ᵥ (H *ᵥ w b) = if a = b then 1 else 0)
    (hw : ∀ a, (∀ c, star (e c) ⬝ᵥ (H *ᵥ w a) = 0 ∧ star (f c) ⬝ᵥ (H *ᵥ w a) = 0) ∧
      star z ⬝ᵥ (H *ᵥ w a) = 0)
    (u : Fin N → ℂ) (hu : (∀ c, star (e c) ⬝ᵥ (H *ᵥ u) = 0 ∧ star (f c) ⬝ᵥ (H *ᵥ u) = 0) ∧
      star z ⬝ᵥ (H *ᵥ u) = 0) (huw : ∀ a, star (w a) ⬝ᵥ (H *ᵥ u) = 0) : u = 0  := by
  classical
  let b : ((Fin r ⊕ Fin r) ⊕ (Unit ⊕ Fin k)) → (Fin N → ℂ) := Sum.elim (Sum.elim e f) (Sum.elim (fun _ => z) w)
  let Pm : ((Fin r ⊕ Fin r) ⊕ (Unit ⊕ Fin k)) → ((Fin r ⊕ Fin r) ⊕ (Unit ⊕ Fin k)) → ℂ :=
    fun s t => star (b s) ⬝ᵥ (H *ᵥ b t)
  have hH' : H.IsHermitian := hH
  have hcomm : ∀ x y : Fin N → ℂ, star y ⬝ᵥ (H *ᵥ x) = star (star x ⬝ᵥ (H *ᵥ y)) :=
    fun x y => by
      rw [star_dotProduct, Matrix.star_mulVec, hH, ← Matrix.dotProduct_mulVec]
  have Pee : ∀ a b', Pm (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b')) = 0 := fun a b' => hee a b'
  have Pef : ∀ a b', Pm (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inr b')) = if a = b' then 1 else 0 := fun a b' => hef a b'
  have Pff : ∀ a b', Pm (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inr b')) = 0 := fun a b' => hff a b'
  have Pfe : ∀ a b', Pm (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl b')) = if b' = a then 1 else 0 := by
    intro a b'
    show star (f a) ⬝ᵥ (H *ᵥ e b') = _
    rw [hcomm, hef]
    split_ifs <;> simp
  have Pez : ∀ a, Pm (Sum.inl (Sum.inl a)) (Sum.inr (Sum.inl ())) = 0 := fun a => (hz a).1
  have Pfz : ∀ a, Pm (Sum.inl (Sum.inr a)) (Sum.inr (Sum.inl ())) = 0 := fun a => (hz a).2
  have Pze : ∀ a, Pm (Sum.inr (Sum.inl ())) (Sum.inl (Sum.inl a)) = 0 := by
    intro a
    show star z ⬝ᵥ (H *ᵥ e a) = 0
    rw [hcomm, (hz a).1, star_zero]
  have Pzf : ∀ a, Pm (Sum.inr (Sum.inl ())) (Sum.inl (Sum.inr a)) = 0 := by
    intro a
    show star z ⬝ᵥ (H *ᵥ f a) = 0
    rw [hcomm, (hz a).2, star_zero]
  have Pzz : Pm (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inl ())) ≠ 0 := hzz
  have Pew : ∀ c a, Pm (Sum.inl (Sum.inl c)) (Sum.inr (Sum.inr a)) = 0 := fun c a => ((hw a).1 c).1
  have Pfw : ∀ c a, Pm (Sum.inl (Sum.inr c)) (Sum.inr (Sum.inr a)) = 0 := fun c a => ((hw a).1 c).2
  have Pzw : ∀ a, Pm (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr a)) = 0 := fun a => (hw a).2
  have Pwe : ∀ c a, Pm (Sum.inr (Sum.inr a)) (Sum.inl (Sum.inl c)) = 0 := by
    intro c a
    show star (w a) ⬝ᵥ (H *ᵥ e c) = 0
    rw [hcomm, ((hw a).1 c).1, star_zero]
  have Pwf : ∀ c a, Pm (Sum.inr (Sum.inr a)) (Sum.inl (Sum.inr c)) = 0 := by
    intro c a
    show star (w a) ⬝ᵥ (H *ᵥ f c) = 0
    rw [hcomm, ((hw a).1 c).2, star_zero]
  have Pwz : ∀ a, Pm (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inl ())) = 0 := by
    intro a
    show star (w a) ⬝ᵥ (H *ᵥ z) = 0
    rw [hcomm, (hw a).2, star_zero]
  have Pww : ∀ a b', Pm (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b')) = if a = b' then 1 else 0 := fun a b' => hww a b'
  have hexp : ∀ (s : (Fin r ⊕ Fin r) ⊕ (Unit ⊕ Fin k)) (c : ((Fin r ⊕ Fin r) ⊕ (Unit ⊕ Fin k)) → ℂ),
      star (b s) ⬝ᵥ (H *ᵥ (∑ t, c t • b t)) = ∑ t, c t * Pm s t := by
    intro s c
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul, Pm]
  have hcoef : ∀ c : ((Fin r ⊕ Fin r) ⊕ (Unit ⊕ Fin k)) → ℂ,
      (∀ s, ∑ t, c t * Pm s t = 0) → ∀ t, c t = 0 := by
    intro c hc t
    rcases t with (a | a) | (⟨⟩ | a)
    · have h1 := hc (Sum.inl (Sum.inr a))
      simp [Fintype.sum_sum_type, Pfe, Pff, Pfz, Pfw] at h1
      exact h1
    · have h1 := hc (Sum.inl (Sum.inl a))
      simp [Fintype.sum_sum_type, Pee, Pef, Pez, Pew] at h1
      exact h1
    · have h1 := hc (Sum.inr (Sum.inl ()))
      simp [Fintype.sum_sum_type, Pze, Pzf, Pzw] at h1
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd h1 Pzz
    · have h1 := hc (Sum.inr (Sum.inr a))
      simp [Fintype.sum_sum_type, Pwe, Pwf, Pwz, Pww] at h1
      exact h1
  have hli : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    apply hcoef c _ t
    intro s
    rw [← hexp, hc]
    simp
  have hcard : Fintype.card ((Fin r ⊕ Fin r) ⊕ (Unit ⊕ Fin k)) = Module.finrank ℂ (Fin N → ℂ) := by
    simp [Fintype.card_sum, hN]
    ring
  have hspan : Submodule.span ℂ (Set.range b) = ⊤ := hli.span_eq_top_of_card_eq_finrank' hcard
  have hu_mem : u ∈ Submodule.span ℂ (Set.range b) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hu_mem
  have hall : ∀ s, ∑ t, c t * Pm s t = 0 := by
    intro s
    rw [← hexp, hc]
    rcases s with (a | a) | (⟨⟩ | a)
    · exact (hu.1 a).1
    · exact (hu.1 a).2
    · exact hu.2
    · exact huw a
  have hc0 := hcoef c hall
  rw [← hc]
  exact Finset.sum_eq_zero (fun t _ => by rw [hc0 t, zero_smul])

