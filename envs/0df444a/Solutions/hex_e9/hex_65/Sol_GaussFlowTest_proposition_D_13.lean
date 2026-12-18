-- Prove2me | solution 1 for GaussFlowTest.proposition_D_13
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:26:29.419311+00:00
-- url     : https://prove2.me/submissions/70c42cb2-ce67-463c-9c66-e2912d97992d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion
import Definitions.hex_fe.hex_c3.Def_GaussFlowTest_Testers
import Theorems.hex_75.hex_12.Thm_GaussFlowTest_theorem_E_6
import Theorems.hex_5d.hex_d8.Thm_GaussFlowTest_theorem_F_7
import Theorems.hex_75.hex_d1.Thm_GaussFlowTest_theorem_F_12
import Theorems.hex_a2.hex_2e.Thm_GaussFlowTest_proposition_C_1

namespace W3D13

open GaussFlowTest GaussTesting

theorem Uq_mono (q : ℕ) {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) : Uq q x ≤ Uq q y := by
  unfold Uq
  have h1 : 0 ≤ 1 - y := by linarith
  have h2 : 1 - y ≤ 1 - x := by linarith
  have := pow_le_pow_left₀ h1 h2 q
  linarith

theorem Uq_nonneg (q : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ Uq q x := by
  unfold Uq
  have := pow_le_one₀ (by linarith : (0 : ℝ) ≤ 1 - x) (by linarith : 1 - x ≤ 1) (n := q)
  linarith

theorem Uq_le_one (q : ℕ) {x : ℝ} (h1 : x ≤ 1) : Uq q x ≤ 1 := by
  unfold Uq
  have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - x) q
  linarith

theorem ellK_mono {κ : ℝ} (hκ : 0 ≤ κ) {x y : ℝ} (hxy : x ≤ y) : ellK κ x ≤ ellK κ y := by
  unfold ellK
  split_ifs with h1 h2 h2
  · have : 0 ≤ κ * ((y - x) * (1 - x - y)) :=
      mul_nonneg hκ (mul_nonneg (by linarith) (by linarith))
    nlinarith
  · nlinarith [mul_nonneg hκ (sq_nonneg (2 * x - 1))]
  · linarith
  · exact le_rfl

theorem ellK_le {κ : ℝ} (hκ : 0 ≤ κ) (x : ℝ) : ellK κ x ≤ κ := by
  unfold ellK
  split_ifs
  · nlinarith [mul_nonneg hκ (sq_nonneg (2 * x - 1))]
  · exact le_rfl

theorem ellK_nonneg {κ : ℝ} (hκ : 0 ≤ κ) {x : ℝ} (h0 : 0 ≤ x) : 0 ≤ ellK κ x := by
  unfold ellK
  split_ifs with h
  · have : 0 ≤ 1 - x := by linarith
    positivity
  · exact hκ

theorem ellB_mono {x y : ℝ} (hxy : x ≤ y) : ellB x ≤ ellB y :=
  ellK_mono (by norm_num) (ellK_mono (by norm_num) hxy)

theorem ellB_le (x : ℝ) : ellB x ≤ 1 / 8 := ellK_le (by norm_num) _

theorem ellB_nonneg {x : ℝ} (h0 : 0 ≤ x) : 0 ≤ ellB x :=
  ellK_nonneg (by norm_num) (ellK_nonneg (by norm_num) h0)

theorem distTo_nonneg {α : Type*} (ψ : Ell2 α) (C : Set (Ell2 α)) : 0 ≤ distTo ψ C := by
  unfold distTo
  apply Real.sInf_nonneg
  rintro _ ⟨g, _, rfl⟩
  exact Real.sqrt_nonneg _

theorem distTo_le_one {α : Type*} (ψ : Ell2 α) (C : Set (Ell2 α)) : distTo ψ C ≤ 1 := by
  unfold distTo
  by_cases h : (pdist ψ '' C).Nonempty
  · obtain ⟨_, ⟨g, hg, rfl⟩⟩ := h
    have hbdd : BddBelow (pdist ψ '' C) := ⟨0, by
      rintro _ ⟨g', _, rfl⟩
      exact Real.sqrt_nonneg _⟩
    refine (csInf_le hbdd ⟨g, hg, rfl⟩).trans ?_
    · unfold pdist
      rw [Real.sqrt_le_one]
      nlinarith [norm_nonneg (inner ℂ g ψ)]
  · rw [Set.not_nonempty_iff_eq_empty.1 h, Real.sInf_empty]
    norm_num

theorem sep_iff (F G : ℝ → ℝ) (a2 b2 : ℝ) (h0 : 0 ≤ a2) (hb : b2 ≤ 1)
    (hF : ∀ x ∈ Set.Icc 0 a2, F x ≤ F a2) (hG : ∀ x ∈ Set.Icc b2 1, G b2 ≤ G x) :
    (∃ U L : ℝ, U < L ∧ (∀ x ∈ Set.Icc 0 a2, F x ≤ U) ∧ ∀ x ∈ Set.Icc b2 1, L ≤ G x) ↔
      F a2 < G b2 := by
  constructor
  · rintro ⟨U, L, hUL, hU, hL⟩
    have h1 := hU a2 ⟨h0, le_rfl⟩
    have h2 := hL b2 ⟨le_rfl, hb⟩
    linarith
  · intro h
    exact ⟨F a2, G b2, h, hF, hG⟩

theorem tol_lemma (F G : ℝ → ℝ) (r d a b δ : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1)
    (hFmono : ∀ x y, x ≤ y → y ≤ 1 → F x ≤ F y) (hGmono : ∀ x y, x ≤ y → G x ≤ G y)
    (hlow : G (d ^ 2) ≤ r) (hup : r ≤ F (d ^ 2))
    (hF0 : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ F x) (hF1 : ∀ x, x ≤ 1 → F x ≤ 1)
    (hG0 : ∀ x, 0 ≤ x → 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1)
    (hsep : F (a ^ 2) < G (b ^ 2)) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (d ≤ a → 1 - δ / 2 ≤ thresholdAccept
      ⌈8 * G (b ^ 2) / (G (b ^ 2) - F (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
      ((G (b ^ 2) + F (a ^ 2)) / 2) r) ∧
    (b ≤ d → thresholdAccept
      ⌈8 * G (b ^ 2) / (G (b ^ 2) - F (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
      ((G (b ^ 2) + F (a ^ 2)) / 2) r ≤ δ / 2) := by
  have ha1 : a ≤ 1 := by linarith
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  have hC := proposition_C_1.2 (F (a ^ 2)) (G (b ^ 2)) δ (hF0 _ (sq_nonneg a) ha2) hsep (hG1 _)
    hδ0 hδ1
  constructor
  · intro hda
    have hr0 : 0 ≤ r := le_trans (hG0 _ (sq_nonneg d)) hlow
    have hrU : r ≤ F (a ^ 2) := hup.trans (hFmono _ _ (pow_le_pow_left₀ hd0 hda 2) ha2)
    have := hC.1 r hr0 hrU
    linarith
  · intro hbd
    have hb0 : 0 ≤ b := by linarith
    have hrL : G (b ^ 2) ≤ r := le_trans (hGmono _ _ (pow_le_pow_left₀ hb0 hbd 2)) hlow
    have hr1 : r ≤ 1 := hup.trans (hF1 _ hd2)
    exact hC.2 r hrL hr1

end W3D13

open GaussFlowTest
open GaussTesting FermiCap.Gaussian Asymptotics

/-- **Proposition D.13** (separation conditions for the basic tests), arXiv:2609.40270v1, p. 41.
Let `0 ≤ a < b ≤ 1`, `0 < δ < 1`. The near bound `U_q(d²)` on `[0, a²]` and the far bound on
`[b², 1]` are strictly separated iff `U₂(a²) < ℓ_κ(b²)` (D.151), `κ = 1/8, 1/6, 1/8, 1/4` for
`G_F, S, G0, C`, resp. `U₃(a²) < (4/9)ℓ_B(b²)` (D.152), `U₄(a²) < ℓ_B(b²)` (D.153) for the three-copy
and four-copy difference tests for `G`. Under each condition Proposition C.1 (threshold
`(𝒰 + L)/2`, `M = ⌈8L/(L − 𝒰)² log(2/δ)⌉` blocks of `q = 2, 3, 4` copies, `𝒰` and `L` the two sides)
gives an `(a, b)` tolerant test with each error at most `δ/2`. -/
theorem solution (a b δ : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ κ : ℝ, (κ = 1 / 8 ∨ κ = 1 / 6 ∨ κ = 1 / 4) →
      ((∃ U L : ℝ, U < L ∧ (∀ x ∈ Set.Icc 0 (a ^ 2), Uq 2 x ≤ U) ∧
          ∀ x ∈ Set.Icc (b ^ 2) 1, L ≤ ellK κ x) ↔ Uq 2 (a ^ 2) < ellK κ (b ^ 2))) ∧
    ((∃ U L : ℝ, U < L ∧ (∀ x ∈ Set.Icc 0 (a ^ 2), Uq 3 x ≤ U) ∧
        ∀ x ∈ Set.Icc (b ^ 2) 1, L ≤ 4 / 9 * ellB x) ↔ Uq 3 (a ^ 2) < 4 / 9 * ellB (b ^ 2)) ∧
    ((∃ U L : ℝ, U < L ∧ (∀ x ∈ Set.Icc 0 (a ^ 2), Uq 4 x ≤ U) ∧
        ∀ x ∈ Set.Icc (b ^ 2) 1, L ≤ ellB x) ↔ Uq 4 (a ^ 2) < ellB (b ^ 2)) ∧
    (∀ (n : ℕ) (T : Set (Ell2 (Qubits n))) (K : ClosedSubmodule ℂ (Ell2 (Fin 2 → Qubits n))) (κ : ℝ),
      ((T = Gf n ∧ K = testGf n ∧ κ = 1 / 8) ∨ (T = slaterSet n ∧ K = testS2 n ∧ κ = 1 / 6)) →
      Uq 2 (a ^ 2) < ellK κ (b ^ 2) → ∀ ψ : Ell2 (Qubits n), ‖ψ‖ = 1 →
        (distTo ψ T ≤ a → 1 - δ / 2 ≤ thresholdAccept
          ⌈8 * ellK κ (b ^ 2) / (ellK κ (b ^ 2) - Uq 2 (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
          ((ellK κ (b ^ 2) + Uq 2 (a ^ 2)) / 2) (rejProb K ψ)) ∧
        (b ≤ distTo ψ T → thresholdAccept
          ⌈8 * ellK κ (b ^ 2) / (ellK κ (b ^ 2) - Uq 2 (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
          ((ellK κ (b ^ 2) + Uq 2 (a ^ 2)) / 2) (rejProb K ψ) ≤ δ / 2)) ∧
    (∀ (n : ℕ) (T : Set (Ell2 (Fin n → ℕ))) (K : ClosedSubmodule ℂ (Ell2 (Fin 2 → Fin n → ℕ))) (κ : ℝ),
      ((T = Gb0 n ∧ K = testG0q n 2 ∧ κ = 1 / 8) ∨ (T = Coh n ∧ K = testCq n 2 ∧ κ = 1 / 4)) →
      Uq 2 (a ^ 2) < ellK κ (b ^ 2) → ∀ ψ : Ell2 (Fin n → ℕ), ‖ψ‖ = 1 →
        (distTo ψ T ≤ a → 1 - δ / 2 ≤ thresholdAccept
          ⌈8 * ellK κ (b ^ 2) / (ellK κ (b ^ 2) - Uq 2 (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
          ((ellK κ (b ^ 2) + Uq 2 (a ^ 2)) / 2) (rejProb K ψ)) ∧
        (b ≤ distTo ψ T → thresholdAccept
          ⌈8 * ellK κ (b ^ 2) / (ellK κ (b ^ 2) - Uq 2 (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
          ((ellK κ (b ^ 2) + Uq 2 (a ^ 2)) / 2) (rejProb K ψ) ≤ δ / 2)) ∧
    (∀ n : ℕ, Uq 3 (a ^ 2) < 4 / 9 * ellB (b ^ 2) → ∀ ψ : Ell2 (Fin n → ℕ), ‖ψ‖ = 1 →
        (distTo ψ (Gb n) ≤ a → 1 - δ / 2 ≤ thresholdAccept
          ⌈8 * (4 / 9 * ellB (b ^ 2)) / (4 / 9 * ellB (b ^ 2) - Uq 3 (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
          ((4 / 9 * ellB (b ^ 2) + Uq 3 (a ^ 2)) / 2) (rejProb (testGq n 3) ψ)) ∧
        (b ≤ distTo ψ (Gb n) → thresholdAccept
          ⌈8 * (4 / 9 * ellB (b ^ 2)) / (4 / 9 * ellB (b ^ 2) - Uq 3 (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
          ((4 / 9 * ellB (b ^ 2) + Uq 3 (a ^ 2)) / 2) (rejProb (testGq n 3) ψ) ≤ δ / 2)) ∧
    (∀ n : ℕ, Uq 4 (a ^ 2) < ellB (b ^ 2) → ∀ ψ : Ell2 (Fin n → ℕ), ‖ψ‖ = 1 →
        (distTo ψ (Gb n) ≤ a → 1 - δ / 2 ≤ thresholdAccept
          ⌈8 * ellB (b ^ 2) / (ellB (b ^ 2) - Uq 4 (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
          ((ellB (b ^ 2) + Uq 4 (a ^ 2)) / 2) (Rdiff4 ψ)) ∧
        (b ≤ distTo ψ (Gb n) → thresholdAccept
          ⌈8 * ellB (b ^ 2) / (ellB (b ^ 2) - Uq 4 (a ^ 2)) ^ 2 * Real.log (2 / δ)⌉₊
          ((ellB (b ^ 2) + Uq 4 (a ^ 2)) / 2) (Rdiff4 ψ) ≤ δ / 2)) := by
  have ha1 : a ≤ 1 := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  have ha20 : 0 ≤ a ^ 2 := sq_nonneg a
  have hUmono : ∀ q : ℕ, ∀ x y : ℝ, x ≤ y → y ≤ 1 → Uq q x ≤ Uq q y :=
    fun q x y hxy hy => W3D13.Uq_mono q hxy hy
  have hUnn : ∀ q : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ Uq q x :=
    fun q x h0 h1 => W3D13.Uq_nonneg q h0 h1
  have hU1 : ∀ q : ℕ, ∀ x : ℝ, x ≤ 1 → Uq q x ≤ 1 := fun q x h1 => W3D13.Uq_le_one q h1
  have hFsup : ∀ q : ℕ, ∀ x ∈ Set.Icc 0 (a ^ 2), Uq q x ≤ Uq q (a ^ 2) :=
    fun q x hx => W3D13.Uq_mono q hx.2 ha2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro κ hκ
    have hκ0 : 0 ≤ κ := by rcases hκ with h | h | h <;> rw [h] <;> norm_num
    exact W3D13.sep_iff (Uq 2) (ellK κ) (a ^ 2) (b ^ 2) ha20 hb2 (hFsup 2)
      (fun x hx => W3D13.ellK_mono hκ0 hx.1)
  · exact W3D13.sep_iff (Uq 3) (fun x => 4 / 9 * ellB x) (a ^ 2) (b ^ 2) ha20 hb2 (hFsup 3)
      (fun x hx => by
        show 4 / 9 * ellB (b ^ 2) ≤ 4 / 9 * ellB x
        have := W3D13.ellB_mono hx.1; linarith)
  · exact W3D13.sep_iff (Uq 4) ellB (a ^ 2) (b ^ 2) ha20 hb2 (hFsup 4)
      (fun x hx => W3D13.ellB_mono hx.1)
  · intro n T K κ hcase hsep ψ hψ
    have hd0 := W3D13.distTo_nonneg ψ T
    have hd1 := W3D13.distTo_le_one ψ T
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨⟨hl, hu⟩, -⟩ := theorem_E_6 n ψ hψ
      exact W3D13.tol_lemma (Uq 2) (ellK (1 / 8)) _ _ a b δ hd0 hd1 ha hab hb (hUmono 2)
        (fun x y h => W3D13.ellK_mono (by norm_num) h) hl hu (hUnn 2) (hU1 2)
        (fun x h => W3D13.ellK_nonneg (by norm_num) h)
        (fun x => (W3D13.ellK_le (by norm_num) x).trans (by norm_num)) hsep hδ0 hδ1
    · obtain ⟨-, ⟨hl, hu⟩, -⟩ := theorem_E_6 n ψ hψ
      exact W3D13.tol_lemma (Uq 2) (ellK (1 / 6)) _ _ a b δ hd0 hd1 ha hab hb (hUmono 2)
        (fun x y h => W3D13.ellK_mono (by norm_num) h) hl hu (hUnn 2) (hU1 2)
        (fun x h => W3D13.ellK_nonneg (by norm_num) h)
        (fun x => (W3D13.ellK_le (by norm_num) x).trans (by norm_num)) hsep hδ0 hδ1
  · intro n T K κ hcase hsep ψ hψ
    have hd0 := W3D13.distTo_nonneg ψ T
    have hd1 := W3D13.distTo_le_one ψ T
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨hl, hu, -⟩ := theorem_F_7 n ψ hψ
      exact W3D13.tol_lemma (Uq 2) (ellK (1 / 8)) _ _ a b δ hd0 hd1 ha hab hb (hUmono 2)
        (fun x y h => W3D13.ellK_mono (by norm_num) h) hl hu (hUnn 2) (hU1 2)
        (fun x h => W3D13.ellK_nonneg (by norm_num) h)
        (fun x => (W3D13.ellK_le (by norm_num) x).trans (by norm_num)) hsep hδ0 hδ1
    · obtain ⟨-, -, hl, hu, -⟩ := theorem_F_7 n ψ hψ
      exact W3D13.tol_lemma (Uq 2) (ellK (1 / 4)) _ _ a b δ hd0 hd1 ha hab hb (hUmono 2)
        (fun x y h => W3D13.ellK_mono (by norm_num) h) hl hu (hUnn 2) (hU1 2)
        (fun x h => W3D13.ellK_nonneg (by norm_num) h)
        (fun x => (W3D13.ellK_le (by norm_num) x).trans (by norm_num)) hsep hδ0 hδ1
  · intro n hsep ψ hψ
    have hd0 := W3D13.distTo_nonneg ψ (Gb n)
    have hd1 := W3D13.distTo_le_one ψ (Gb n)
    obtain ⟨-, ⟨h1, h2, h3⟩, -⟩ := theorem_F_12 n ψ hψ
    exact W3D13.tol_lemma (Uq 3) (fun x => 4 / 9 * ellB x) _ _ a b δ hd0 hd1 ha hab hb (hUmono 3)
      (fun x y h => by
        show 4 / 9 * ellB x ≤ 4 / 9 * ellB y
        have := W3D13.ellB_mono h; linarith) (h1.trans h2) h3
      (hUnn 3) (hU1 3)
      (fun x h => by
        show 0 ≤ 4 / 9 * ellB x
        have := W3D13.ellB_nonneg h; linarith)
      (fun x => by
        show 4 / 9 * ellB x ≤ 1
        have := W3D13.ellB_le x; linarith) hsep hδ0 hδ1
  · intro n hsep ψ hψ
    have hd0 := W3D13.distTo_nonneg ψ (Gb n)
    have hd1 := W3D13.distTo_le_one ψ (Gb n)
    obtain ⟨⟨h1, h2⟩, -⟩ := theorem_F_12 n ψ hψ
    exact W3D13.tol_lemma (Uq 4) ellB _ _ a b δ hd0 hd1 ha hab hb (hUmono 4)
      (fun x y h => W3D13.ellB_mono h) h1 h2 (hUnn 4) (hU1 4)
      (fun x h => W3D13.ellB_nonneg h)
      (fun x => (W3D13.ellB_le x).trans (by norm_num)) hsep hδ0 hδ1
