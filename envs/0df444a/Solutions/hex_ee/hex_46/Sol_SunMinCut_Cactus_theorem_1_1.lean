-- Prove2me | solution 1 for SunMinCut.Cactus.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:26:06.087463+00:00
-- url     : https://prove2.me/submissions/fb67a3ea-2ef4-4ad2-997b-a771a8e41118
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_cc.hex_e6.Def_SunMinCut_Cactus_Graph
import Definitions.hex_2b.hex_bf.Def_SunMinCut_Cactus_CactusGraph
import Definitions.hex_2e.hex_cf.Def_SunMinCut_Cactus_Machine
import Theorems.hex_d6.hex_e4.Thm_SunMinCut_Cactus_theorem_2_1

section
open MeasureTheory

namespace SunMinCut.Dev.T11
open SunMinCut.Cactus

lemma run_stable (P : Program) (x : ℤ → ℝ) (ω : Tape) (t : ℕ)
    (h : (run P x ω t).halted = true) (d : ℕ) : run P x ω (t + d) = run P x ω t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have : run P x ω (t + (d + 1)) = step P ω (run P x ω (t + d)) := by
      unfold run
      rw [← add_assoc, Function.iterate_succ_apply']
    rw [this, ih]
    unfold step
    simp [h]

lemma run_mono (P : Program) (x : ℤ → ℝ) (ω : Tape) {t t' : ℕ} (htt : t ≤ t')
    (h : (run P x ω t).halted = true) : run P x ω t' = run P x ω t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htt
  exact run_stable P x ω t h d

lemma supportCount_le {n m : ℕ} (G : Graph n m) : supportCount G ≤ m := by
  classical
  unfold supportCount
  exact (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans (by simp))

lemma n_le_two_m {n m : ℕ} (hn : 2 ≤ n) (G : Graph n m) (hconn : Connected G) : n ≤ 2 * m := by
  classical
  have hex : ∀ v : Fin n, ∃ e : Fin m, v ∈ G.ends e := by
    intro v
    obtain ⟨w, hw⟩ : ∃ w : Fin n, w ≠ v := by
      by_cases h : v = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
    obtain ⟨p⟩ := hconn.preconnected v w
    cases p with
    | nil => exact absurd rfl hw
    | cons h _ =>
      rename_i z
      rw [supportGraph, SimpleGraph.fromRel_adj] at h
      obtain ⟨_, h2⟩ := h
      rcases h2 with ⟨e, he⟩ | ⟨e, he⟩
      · exact ⟨e, by rw [he]; simp⟩
      · exact ⟨e, by rw [he]; simp⟩
  choose f hf using hex
  have hfib : ∀ e : Fin m, (Finset.univ.filter fun v => f v = e).card ≤ 2 := by
    intro e
    obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (G.ends e)
    have h : G.ends e = s(x, y) := hxy.symm
    calc (Finset.univ.filter fun v => f v = e).card ≤ ({x, y} : Finset (Fin n)).card := by
          apply Finset.card_le_card
          intro v hv
          have := hf v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rw [hv, h, Sym2.mem_iff] at this
          simpa using this
      _ ≤ 2 := Finset.card_le_two
  have := Finset.card_le_mul_card_image (Finset.univ : Finset (Fin n)) 2 (f := f)
    (fun e _ => hfib e)
  have h2 : (Finset.univ.image f).card ≤ m := by
    calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := by simp
  simp at this
  omega

end SunMinCut.Dev.T11

namespace SunMinCut.Cactus
open SunMinCut.Dev.T11

theorem chk_theorem_1_1 :
    ∀ ζ : ℝ, 0 < ζ → ∃ P : Program, Admissible P ∧ ∃ C : ℝ,
      ∀ (n m : ℕ), 2 ≤ n → ∀ G : Graph n m, Positive G → Connected G →
      ∀ l : List ℝ, GraphCode G l →
        HaltsWithin P l (C * m * Real.log n) ∧
        tapeMeasure {ω | ¬ ∃ (S : Finset (Fin n)) (q e : ℕ) (K : MGraph q e) (π : Fin n → Fin q),
          CutCactusOut S K π (outputAt P l (C * m * Real.log n) ω) ∧
          IsMinCut G S ∧ RepresentsMinCuts G K π} ≤
          ENNReal.ofReal ((n : ℝ) ^ (-ζ)) := by
  intro ζ hζ
  obtain ⟨P, hadm, C, hall⟩ := theorem_2_1 ζ hζ
  refine ⟨P, hadm, 8 * |C|, ?_⟩
  intro n m hn G hpos hconn l hl
  obtain ⟨hhalt, -, hmeas⟩ := hall n m hn G hpos hconn l hl
  set B1 : ℝ := C * ((m : ℝ) + ((supportCount G : ℝ) + n) * Real.log (2 * n)) with hB1
  set B2 : ℝ := 8 * |C| * m * Real.log n with hB2
  have hs : (supportCount G : ℝ) ≤ m := by exact_mod_cast supportCount_le G
  have hnm : (n : ℝ) ≤ 2 * m := by exact_mod_cast n_le_two_m hn G hconn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hlog2' : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlogn : (1 : ℝ) / 2 ≤ Real.log n := hlog2'.trans hlog2
  have hlog2n : Real.log (2 * n) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) (by positivity)]; linarith
  have hlog2n0 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hX : (m : ℝ) + ((supportCount G : ℝ) + n) * Real.log (2 * n) ≤ m * (1 + 6 * Real.log n) := by
    have h1 : ((supportCount G : ℝ) + n) ≤ 3 * m := by linarith
    have h2 : ((supportCount G : ℝ) + n) * Real.log (2 * n) ≤ (3 * m) * (2 * Real.log n) := by
      apply mul_le_mul h1 hlog2n hlog2n0 (by positivity)
    nlinarith
  have hX0 : 0 ≤ (m : ℝ) + ((supportCount G : ℝ) + n) * Real.log (2 * n) := by positivity
  have hBB : B1 ≤ B2 := by
    calc B1 ≤ |C| * ((m : ℝ) + ((supportCount G : ℝ) + n) * Real.log (2 * n)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hX0
      _ ≤ |C| * (m * (1 + 6 * Real.log n)) := mul_le_mul_of_nonneg_left hX (abs_nonneg C)
      _ ≤ B2 := by
          rw [hB2]
          have : (1 : ℝ) + 6 * Real.log n ≤ 8 * Real.log n := by linarith
          have h3 : (m : ℝ) * (1 + 6 * Real.log n) ≤ m * (8 * Real.log n) :=
            mul_le_mul_of_nonneg_left this hm0
          nlinarith [abs_nonneg C]
  have hfl : ⌊B1⌋₊ ≤ ⌊B2⌋₊ := Nat.floor_le_floor hBB
  have hrun : ∀ ω : Tape, run P (inputMem l) ω ⌊B2⌋₊ = run P (inputMem l) ω ⌊B1⌋₊ :=
    fun ω => run_mono P (inputMem l) ω hfl (hhalt ω)
  have hout : ∀ ω : Tape, outputAt P l B2 ω = outputAt P l B1 ω := by
    intro ω; unfold outputAt; rw [hrun ω]
  refine ⟨fun ω => by rw [hrun ω]; exact hhalt ω, ?_⟩
  refine le_trans (MeasureTheory.measure_mono ?_) hmeas
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  rintro ⟨S, q, e, K, π, h1, h2, h3, h4⟩
  apply hω
  refine ⟨S, q, e, K, π, ?_, h2, h3⟩
  rw [hout ω]; exact h1

end SunMinCut.Cactus
end

open SunMinCut.Cactus in
theorem solution : type_of% @SunMinCut.Cactus.chk_theorem_1_1 := @SunMinCut.Cactus.chk_theorem_1_1
