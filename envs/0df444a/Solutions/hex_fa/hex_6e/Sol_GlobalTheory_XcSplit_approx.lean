-- Prove2me | solution 1 for GlobalTheory.XcSplit.approx
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T09:32:53.833344+00:00
-- url     : https://prove2.me/submissions/4c53458e-0563-4d3f-9587-44831063b924

import Mathlib
set_option maxHeartbeats 400000

open NumberField IsDedekindDomain TensorProduct
open scoped WithZero
noncomputable section
open Topology

theorem solution {F E K : Type} [Field F] [Field E] [Algebra F E] [Field K] [Algebra F K] [Valued K ℤᵐ⁰]
    (hd : DenseRange (algebraMap F K)) (s : E ⊗[F] K ≃+* K × K) (hs : ∀ c : K, s ((1 : E) ⊗ₜ[F] c) = (c, c))
    (t : E ⊗[F] K) (r : K) (hr : r ≠ 0) :
    ∃ x : E, Valued.v ((s (x ⊗ₜ[F] (1 : K))).1 - (s t).1) < Valued.v r ∧
      Valued.v ((s (x ⊗ₜ[F] (1 : K))).2 - (s t).2) < Valued.v r := by
  classical
  have key : ∀ t : E ⊗[F] K, ∀ r : K, r ≠ 0 → ∃ x : E,
      Valued.v ((s (x ⊗ₜ[F] (1 : K))).1 - (s t).1) < Valued.v r ∧
      Valued.v ((s (x ⊗ₜ[F] (1 : K))).2 - (s t).2) < Valued.v r := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      intro r hr
      refine ⟨0, ?_⟩
      have : (0 : ℤᵐ⁰) < Valued.v r := zero_lt_iff.mpr (by simpa using hr)
      simpa using And.intro this this
    | tmul e c =>
      intro r hr
      set u := s (e ⊗ₜ[F] (1 : K)) with hu
      set w := (Valued.v : Valuation K ℤᵐ⁰).restrict with hw
      have hv : 0 < w r := zero_lt_iff.mpr (by simpa using hr)
      set m := max (max (w u.1) (w u.2)) 1 with hm
      have hm1 : 1 ≤ m := le_max_right _ _
      have hmpos : 0 < m := lt_of_lt_of_le zero_lt_one hm1
      have hm0 : m ≠ 0 := hmpos.ne'
      set γ := w r / m with hγ
      have hγ0 : γ ≠ 0 := div_ne_zero hv.ne' hm0
      have hmγ : m * γ = w r := by
        rw [hγ]; exact mul_div_cancel₀ _ hm0
      have hc : c ∈ closure (Set.range (algebraMap F K)) := by rw [hd.closure_range]; trivial
      have hnb : {y | w (y - c) < γ} ∈ 𝓝 c :=
        Valued.mem_nhds.mpr ⟨Units.mk0 γ hγ0, subset_rfl⟩
      obtain ⟨_, hz, ⟨f, rfl⟩⟩ := mem_closure_iff_nhds.mp hc _ hnb
      have hz' : w (algebraMap F K f - c) < γ := hz
      have hbound : ∀ a : K, w a ≤ m → Valued.v (a * (algebraMap F K f - c)) < Valued.v r := by
        intro a ha
        rw [← Valuation.restrict_lt_iff, map_mul]
        calc w a * w (algebraMap F K f - c) ≤ m * w (algebraMap F K f - c) :=
              mul_le_mul_left ha _
          _ < m * γ := mul_lt_mul_of_pos_left hz' hmpos
          _ = w r := hmγ
      refine ⟨algebraMap F E f * e, ?_⟩
      have hx : s ((algebraMap F E f * e) ⊗ₜ[F] (1 : K)) =
          (algebraMap F K f, algebraMap F K f) * u := by
        have : (algebraMap F E f * e) ⊗ₜ[F] (1 : K) =
            ((1 : E) ⊗ₜ[F] algebraMap F K f) * (e ⊗ₜ[F] (1 : K)) := by
          rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one]
        rw [this, map_mul, hs]
      have hy : s (e ⊗ₜ[F] c) = (c, c) * u := by
        have : e ⊗ₜ[F] c = ((1 : E) ⊗ₜ[F] c) * (e ⊗ₜ[F] (1 : K)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rw [this, map_mul, hs]
      rw [hx, hy]
      constructor
      · have : ((algebraMap F K f, algebraMap F K f) * u).1 - ((c, c) * u).1 =
            u.1 * (algebraMap F K f - c) := by
          simp only [Prod.fst_mul]; ring
        rw [this]
        exact hbound _ (le_trans (le_max_left _ _) (le_max_left _ _))
      · have : ((algebraMap F K f, algebraMap F K f) * u).2 - ((c, c) * u).2 =
            u.2 * (algebraMap F K f - c) := by
          simp only [Prod.snd_mul]; ring
        rw [this]
        exact hbound _ (le_trans (le_max_right _ _) (le_max_left _ _))
    | add t1 t2 h1 h2 =>
      intro r hr
      obtain ⟨x1, hx1, hx1'⟩ := h1 r hr
      obtain ⟨x2, hx2, hx2'⟩ := h2 r hr
      refine ⟨x1 + x2, ?_, ?_⟩
      · have : (s ((x1 + x2) ⊗ₜ[F] (1 : K))).1 - (s (t1 + t2)).1 =
            ((s (x1 ⊗ₜ[F] (1 : K))).1 - (s t1).1) + ((s (x2 ⊗ₜ[F] (1 : K))).1 - (s t2).1) := by
          rw [TensorProduct.add_tmul, map_add, map_add]; simp only [Prod.fst_add]; ring
        rw [this]; exact Valuation.map_add_lt _ hx1 hx2
      · have : (s ((x1 + x2) ⊗ₜ[F] (1 : K))).2 - (s (t1 + t2)).2 =
            ((s (x1 ⊗ₜ[F] (1 : K))).2 - (s t1).2) + ((s (x2 ⊗ₜ[F] (1 : K))).2 - (s t2).2) := by
          rw [TensorProduct.add_tmul, map_add, map_add]; simp only [Prod.snd_add]; ring
        rw [this]; exact Valuation.map_add_lt _ hx1' hx2'
  exact key t r hr
