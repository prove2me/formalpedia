-- Prove2me | solution 1 for QuadExt.Main.theorem_8_9
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T10:42:16.811534+00:00
-- url     : https://prove2.me/submissions/d86d8864-e16c-4f74-8cff-e7a09d7d287c

import Mathlib
import Definitions.hex_c6.hex_96.Def_QuadExt_Main_SeededExt
import Definitions.hex_89.hex_d9.Def_QuadExt_Main_RankCombiner

open QuadExt.Main

namespace P2M_d28c6100

lemma one_le_rank_of_mulVec_ne_zero {F : Type} [Field F] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) F) (y : Fin k → F) (hy : Matrix.mulVec A y ≠ 0) :
    1 ≤ A.rank := by
  unfold Matrix.rank
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [Submodule.finrank_eq_zero] at h0
  apply hy
  have hmem : Matrix.mulVec A y ∈ LinearMap.range A.mulVecLin := ⟨y, rfl⟩
  rw [h0] at hmem
  exact (Submodule.mem_bot F).1 hmem

/-- The total variation distance between a point mass and the uniform law on `𝔽₂¹` is `1/2`. -/
lemma tv_pure_zero :
    SSNonExt.TV (PMF.pure (0 : Fin 1 → ZMod 2)) (PMF.uniformOfFintype (Fin 1 → ZMod 2)) = 1 / 2 := by
  unfold SSNonExt.TV IsingLTL.BeliefProp.tvDist
  have hcard : Fintype.card (Fin 1 → ZMod 2) = 2 := by
    simp [ZMod.card]
  have hterm : ∀ x : Fin 1 → ZMod 2,
      |((PMF.pure (0 : Fin 1 → ZMod 2)) x).toReal -
        ((PMF.uniformOfFintype (Fin 1 → ZMod 2)) x).toReal| = 1 / 2 := by
    intro x
    rw [PMF.uniformOfFintype_apply, hcard, PMF.pure_apply]
    by_cases hx : x = 0
    · norm_num [hx]
    · norm_num [hx]
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  simp [hcard]

end P2M_d28c6100

open P2M_d28c6100 in
theorem solution : ¬ (∀ (h m n N ℓ m' d : ℕ) (hh : 0 < h) (hm : 0 < m) (r ε δ : ℝ)
    (U : Fin N → Matrix (Fin m) (Fin n) (GaloisField 2 h)) (hU : IsRankCombiner d r ε U)
    (LExt : (Fin (h * m) → ZMod 2) → (Fin ℓ → ZMod 2) → (Fin m' → ZMod 2))
    (hLExt : IsSLSE m δ δ LExt)
    (e : Module.Basis (Fin h) (ZMod 2) (GaloisField 2 h)),
    IsRankCombiner (d * h) (r / (h * m)) (ε + δ) (fieldReduce e LExt U)) := by
  classical
  intro H
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 1) = 1 := GaloisField.finrank 2 one_ne_zero
  let e : Module.Basis (Fin 1) (ZMod 2) (GaloisField 2 1) :=
    Module.finBasisOfFinrankEq _ _ hfin
  -- the rank combiner `U = (1)` over `𝔽_{2}` (as `GaloisField 2 1`)
  have hU : IsRankCombiner (F := GaloisField 2 1) 1 1 0
      (fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) (GaloisField 2 1))) := by
    refine ⟨by simp, ?_⟩
    intro k hk G hG
    set y0 : Fin k → GaloisField 2 1 := Pi.single ⟨0, hk⟩ 1 with hy0
    have hy0ne : y0 ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, hk⟩
      simp [hy0] at this
    have hG0 : Matrix.mulVec (G 0) y0 ≠ 0 := by
      intro hz
      have h1 := hG y0 hy0ne
      have hrange : Set.range (fun i : Fin 1 => Matrix.mulVec (G i) y0) = {0} := by
        ext v
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩
          rw [Fin.fin_one_eq_zero i]
          exact hz
        · rintro rfl
          exact ⟨0, hz⟩
      rw [hrange] at h1
      simp at h1
    rw [Finset.filter_true_of_mem]
    · simp
    · intro t _ c hc
      have hc0 : c 0 ≠ 0 := by
        intro h0
        apply hc
        funext i
        rw [Fin.fin_one_eq_zero i]
        exact h0
      simp only [Matrix.vecMul_one, Fin.sum_univ_one]
      have hne : Matrix.mulVec (c 0 • G 0) y0 ≠ 0 := by
        rw [Matrix.smul_mulVec]
        exact smul_ne_zero hc0 hG0
      have := one_le_rank_of_mulVec_ne_zero _ _ hne
      exact_mod_cast this
  -- the zero "extractor"
  have hL : IsSLSE (n := 1 * 1) (m := 1) (S := Fin 0 → ZMod 2) ((1 : ℕ) : ℝ) (1 / 2) (1 / 2)
      (fun _ _ => 0) := by
    refine ⟨by simp, ?_, ?_⟩
    · intro y
      exact (0 : (Fin (1 * 1) → ZMod 2) →ₗ[ZMod 2] (Fin 1 → ZMod 2)).isLinear
    · intro P _
      have hmap : P.map (fun _ : Fin (1 * 1) → ZMod 2 => (0 : Fin 1 → ZMod 2)) = PMF.pure 0 :=
        PMF.map_const P 0
      rw [Finset.filter_true_of_mem]
      · simp
      · intro y _
        simp only
        rw [hmap, tv_pure_zero]
  have hC := H 1 1 1 1 0 1 1 one_pos one_pos 1 0 (1 / 2)
    (fun _ => (1 : Matrix (Fin 1) (Fin 1) (GaloisField 2 1))) hU (fun _ _ => 0) hL e
  obtain ⟨_, hC2⟩ := hC
  have hG1 : ∀ y : Fin 1 → ZMod 2, y ≠ 0 →
      1 * 1 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        (Set.range fun i : Fin 1 => Matrix.mulVec ((fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1)
          (ZMod 2))) i) y)) := by
    intro y hy
    have hrange : Set.range (fun i : Fin 1 => Matrix.mulVec ((fun _ : Fin 1 =>
        (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))) i) y) = {y} := by
      ext v
      simp
    rw [hrange, finrank_span_singleton hy]
  have hineq := hC2 1 one_pos (fun _ => 1) hG1
  have hpos := lt_of_lt_of_le (show (0:ℝ) < (1 - (0 + 1 / 2)) *
    ↑(Fintype.card (Fin 1 × (Fin 0 → ZMod 2))) by norm_num) hineq
  rw [Nat.cast_pos, Finset.card_pos] at hpos
  obtain ⟨t, ht⟩ := hpos
  have ht' := ht
  simp only [Finset.mem_filter] at ht'
  obtain ⟨_, hgood⟩ := ht'
  · have hc : (fun _ : Fin 1 => (1 : ZMod 2)) ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp at this
    have := hgood _ hc
    have hW : fieldReduce e (fun (_ : Fin (1 * 1) → ZMod 2) (_ : Fin 0 → ZMod 2) =>
        (0 : Fin 1 → ZMod 2))
        (fun _ => (1 : Matrix (Fin 1) (Fin 1) (GaloisField 2 1))) t =
          (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)) := by
      ext a b
      simp [fieldReduce]
    rw [hW] at this
    norm_num at this
