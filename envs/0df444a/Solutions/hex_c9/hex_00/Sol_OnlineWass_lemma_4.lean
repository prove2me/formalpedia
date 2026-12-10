-- Prove2me | solution 1 for OnlineWass.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:33:32.878095+00:00
-- url     : https://prove2.me/submissions/bae53341-8c0f-4b4f-abcb-e43b88b4cb47

import Mathlib
import Definitions.hex_33.hex_98.Def_OnlineWass_Model
import Definitions.hex_d8.hex_3f.Def_OnlineWass_igd

open MeasureTheory

namespace OnlineWassPortLem4

open OnlineWass

private lemma price_nonneg {k m T : ℕ} {Θ : Type*} (M : Model k m Θ)
    (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (γ : Fin T → Fin m → ℝ)
    (H : Fin T → Θ) (t : ℕ) : 0 ≤ price M sel γ H t := by
  induction t with
  | zero => simp [price]
  | succ t ih =>
    intro i
    simp only [price]
    split_ifs
    · exact le_max_right _ _
    · exact ih i

private lemma g_eq_zero_of_price_gt_q {k m : ℕ} {Θ : Type*}
    (M : Model k m Θ) (q : ℝ) (hA : Assumption1 M q) (hf0 : ∀ θ, 0 ≤ M.f 0 θ)
    {p : Fin m → ℝ} (hp : 0 ≤ p) {x : Fin k → ℝ} (hx : x ∈ M.X) (θ : Θ)
    (hmax : IsMaxOn (fun y => M.lagrangian p y θ) M.X x) {i : Fin m} (hpi : q < p i) :
    M.g x θ i = 0 := by
  have hge0 : 0 ≤ M.g x θ i := hA.g_nonneg x hx θ i
  rcases eq_or_lt_of_le hge0 with hzero | hpos
  · exact hzero.symm
  · exfalso
    have hlag0 : M.lagrangian p 0 θ ≤ M.lagrangian p x θ := hmax hA.zero_mem
    have h0_eq : M.lagrangian p 0 θ = M.f 0 θ := by
      simp [Model.lagrangian, hA.g_zero]
    rw [h0_eq] at hlag0
    have hfq : M.f x θ ≤ q * M.g x θ i := hA.f_le_q_mul_g x hx θ i hpos
    have hsum_ge : p i * M.g x θ i ≤ ∑ j, p j * M.g x θ j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hp j) (hA.g_nonneg x hx θ j)) (Finset.mem_univ i)
    have hstrict : q * M.g x θ i < p i * M.g x θ i := mul_lt_mul_of_pos_right hpi hpos
    unfold Model.lagrangian at hlag0
    linarith [hf0 θ]

end OnlineWassPortLem4

open OnlineWass

theorem solution {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (M : Model k m Θ) (q : ℝ) (hA : Assumption1 M q)
    (hf0 : ∀ θ, 0 ≤ M.f 0 θ) (hT : 0 < T) (γ : Fin T → Fin m → ℝ) (hγ : ∀ t i, 0 ≤ γ t i)
    (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (hsel : IsTieBreak M sel)
    (H : Fin T → Θ) (t : ℕ) (_ht : t ≤ T) :
    ‖price M sel γ H t‖ ≤ q + 1 := by
  have hcoord : ∀ s : ℕ, ∀ i : Fin m, price M sel γ H s i ≤ q + 1 := by
    intro s
    induction s with
    | zero =>
      intro i; simp only [price, Pi.zero_apply]; linarith [hA.q_pos]
    | succ s ih =>
      intro i
      simp only [price]
      split_ifs with hs
      · have hps_nn : 0 ≤ price M sel γ H s := OnlineWassPortLem4.price_nonneg M sel γ H s
        refine max_le ?_ (by linarith [hA.q_pos])
        set xt := sel (price M sel γ H s) (H ⟨s, hs⟩)
        have hxt_mem : xt ∈ M.X := hsel.mem _ hps_nn _
        have hxt_max : IsMaxOn (fun y => M.lagrangian (price M sel γ H s) y (H ⟨s, hs⟩)) M.X xt :=
          hsel.isMaxOn _ hps_nn _
        have hsqrt_ge : (1 : ℝ) ≤ √(T : ℝ) := by
          have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT1
        have hinv_le : 1 / √(T : ℝ) ≤ 1 := div_le_one_of_le₀ hsqrt_ge (by positivity)
        have hinv_nn : 0 ≤ 1 / √(T : ℝ) := by positivity
        rcases le_or_gt (price M sel γ H s i) q with hle | hgt
        · have hg1 : M.g xt (H ⟨s, hs⟩) i - γ ⟨s, hs⟩ i ≤ 1 := by
            linarith [hA.g_le_one xt hxt_mem (H ⟨s, hs⟩) i, hγ ⟨s, hs⟩ i]
          nlinarith
        · have hg0 : M.g xt (H ⟨s, hs⟩) i = 0 :=
            OnlineWassPortLem4.g_eq_zero_of_price_gt_q M q hA hf0 hps_nn hxt_mem _ hxt_max hgt
          rw [hg0, zero_sub]
          have hneg : 1 / √(T : ℝ) * -γ ⟨s, hs⟩ i ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hinv_nn (neg_nonpos.mpr (hγ ⟨s, hs⟩ i))
          linarith [ih i]
      · exact ih i
  rw [pi_norm_le_iff_of_nonneg (by linarith [hA.q_pos])]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (OnlineWassPortLem4.price_nonneg M sel γ H t i)]
  exact hcoord t i
