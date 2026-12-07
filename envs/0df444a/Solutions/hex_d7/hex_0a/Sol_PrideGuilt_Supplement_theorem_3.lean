-- Prove2me | solution 1 for PrideGuilt.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:11:58.035946+00:00
-- url     : https://prove2.me/submissions/2e832607-7baa-4f00-baf3-b040a1b7e3b8

import Mathlib
import Definitions.hex_b5.hex_fd.Def_PrideGuilt_Standing
import Definitions.hex_d0.hex_8f.Def_PrideGuilt_optProfit
import Definitions.hex_2c.hex_ab.Def_PrideGuilt_InOmega4
import Definitions.hex_96.hex_92.Def_PrideGuilt_Supplement_InOmega1
import Definitions.hex_d5.hex_18.Def_PrideGuilt_Supplement_InOmega2Zero
import Definitions.hex_b6.hex_3e.Def_PrideGuilt_Supplement_InOmega2One
import Definitions.hex_32.hex_e2.Def_PrideGuilt_Supplement_InOmega3

open Filter Topology

open PrideGuilt
open PrideGuilt.Supplement

open PrideGuilt

/-- **Theorem 3 (continuity and monotonicity of the optimal profit outside `Ω₄`), with the base
mission's demand constraint `D ≥ 0`.**
Huang–Nguyen–Tseng–Chen–Kirshner, *Pride or Guilt?*, M&SOM 26(6) (2024), doi:10.1287/msom.2023.0721, Theorem 3, p.19 (PDF 20).

Under the standing assumptions, let `S = {(γ_P, γ_G) | γ_P > 0, γ_G > 0, γ_P ≠ γ_G}` and consider
the regions `Ω₁, Ω₂⁰, Ω₂¹, Ω₃, Ω₄` of Propositions 2–5. Then, for the optimal profit `Π*`:
(i) `Π*` is continuous (within `S`) at every point of `S` that lies in the closures of two
  different regions among `Ω₁, Ω₂⁰, Ω₂¹, Ω₃, Ω₄`, or of two different regions among
  `Ω₁, Ω₂, Ω₃, Ω₄`; and at every diagonal point `(γ, γ)`, `γ > 0`, lying in the closures of both
  `Ω₂¹` and `Ω₃`, the limits of `Π*` from the side `Δγ = γ_P − γ_G < 0` and from the side
  `Δγ > 0` exist and are equal;
(ii) for every `γ_G > 0`, `γ_P ↦ Π*(γ_P, γ_G)` is nondecreasing on the part of each of `Ω₁`, `Ω₂`
  and `Ω₃` with `γ_P > 0`, `γ_P ≠ γ_G`;
(iii) for every `γ_P > 0`, `γ_G ↦ Π*(γ_P, γ_G)` is nondecreasing on the part of each of `Ω₁`, `Ω₂`
  and `Ω₃` with `γ_G > 0`, `γ_G ≠ γ_P`.

**Formalization Note.** `Π*` is the base mission's `optProfit`, one function on `S` (supremum
over `D ≥ 0`); "`Π*`, as it is defined in each region" is that function, which each proposition
evaluates region by region. A "region boundary" point is a point of `S` in the closures of two
different regions. The family `Ω₁, Ω₂, Ω₃, Ω₄` is listed as well because `Ω₂⁰ ∪ Ω₂¹` does not
cover `Ω₂` when `τ⁰ = 1` or `b₁ = b₀` (both sub-regions are then empty), and the page's "all region
boundaries" includes the boundary of `Ω₂` in those cases too. Since `S` is open, continuity within `S` there is continuity at the point. The
diagonal is outside `S`; `Π*` is not evaluated there. "`∂Π*/∂γ_P ≥ 0` in `Ω₂`" is read as
monotonicity of the sections: `Π*` is not differentiable on the `Ω₂⁰`/`Ω₂¹` boundary inside `Ω₂`,
where it is constant on one side and increasing on the other. -/
theorem solution (P : Params) (hP : Standing P) :
    let S : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2 ∧ q.1 ≠ q.2}
    let V : ℝ × ℝ → ℝ := fun q => optProfit P q.1 q.2
    let R : Fin 5 → Set (ℝ × ℝ) :=
      ![{q | InOmega1 P q.1 q.2}, {q | InOmega2Zero P q.1 q.2}, {q | InOmega2One P q.1 q.2},
        {q | InOmega3 P q.1 q.2}, {q | InOmega4 P q.1 q.2}]
    let T : Fin 4 → Set (ℝ × ℝ) :=
      ![{q | InOmega1 P q.1 q.2}, {q | InOmega2 P q.1 q.2}, {q | InOmega3 P q.1 q.2},
        {q | InOmega4 P q.1 q.2}]
    -- (i) continuity at region boundaries: between the sub-regions Ω₁, Ω₂⁰, Ω₂¹, Ω₃, Ω₄ ...
    (∀ x ∈ S, ∀ i j : Fin 5, i ≠ j → x ∈ closure (R i) → x ∈ closure (R j) →
        ContinuousWithinAt V S x) ∧
    -- ... and between the regions Ω₁, Ω₂, Ω₃, Ω₄ themselves
    (∀ x ∈ S, ∀ i j : Fin 4, i ≠ j → x ∈ closure (T i) → x ∈ closure (T j) →
        ContinuousWithinAt V S x) ∧
    -- (i) equal one-sided limits across the diagonal between Ω₂¹ and Ω₃
    (∀ γ : ℝ, 0 < γ → (γ, γ) ∈ closure (R 2) → (γ, γ) ∈ closure (R 3) →
        ∃ L : ℝ, Tendsto V (𝓝[{q | q.1 < q.2}] (γ, γ)) (𝓝 L) ∧
          Tendsto V (𝓝[{q | q.2 < q.1}] (γ, γ)) (𝓝 L)) ∧
    -- (ii) monotone in γ_P on Ω₁, Ω₂, Ω₃
    (∀ γG : ℝ, 0 < γG →
        MonotoneOn (fun x => optProfit P x γG) {x | 0 < x ∧ x ≠ γG ∧ InOmega1 P x γG} ∧
        MonotoneOn (fun x => optProfit P x γG) {x | 0 < x ∧ x ≠ γG ∧ InOmega2 P x γG} ∧
        MonotoneOn (fun x => optProfit P x γG) {x | 0 < x ∧ x ≠ γG ∧ InOmega3 P x γG}) ∧
    -- (iii) monotone in γ_G on Ω₁, Ω₂, Ω₃
    (∀ γP : ℝ, 0 < γP →
        MonotoneOn (fun y => optProfit P γP y) {y | 0 < y ∧ y ≠ γP ∧ InOmega1 P γP y} ∧
        MonotoneOn (fun y => optProfit P γP y) {y | 0 < y ∧ y ≠ γP ∧ InOmega2 P γP y} ∧
        MonotoneOn (fun y => optProfit P γP y) {y | 0 < y ∧ y ≠ γP ∧ InOmega3 P γP y}) := by
          obtain ⟨Tf, hTf⟩ : ∃ g : ℝ → ℝ → ℝ, ∀ A D, g A D =
              min (max A 0) (2 * D) * (A - min (max A 0) (2 * D) / 2) / (2 * D) := ⟨_, fun _ _ => rfl⟩
          have keyT : ∀ A D t : ℝ, 0 < D → 0 ≤ t → t ≤ 1 → t * (A - t * D) ≤ Tf A D := by
            intro A D t hD ht0 ht1
            rw [hTf, le_div_iff₀ (by positivity)]
            rcases le_total A 0 with hA | hA
            · rw [max_eq_right hA, min_eq_left (by linarith)]
              nlinarith [mul_nonneg ht0 hD.le, mul_nonneg ht0 (mul_nonneg ht0 hD.le)]
            · rw [max_eq_left hA]
              rcases le_total A (2 * D) with h | h
              · rw [min_eq_left h]; nlinarith [sq_nonneg (A - 2 * t * D)]
              · rw [min_eq_right h]
                nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht1) (show 0 ≤ A - D - t * D by nlinarith)) hD.le]
          have Tle : ∀ A D : ℝ, 0 < D → Tf A D ≤ max A 0 := by
            intro A D hD
            rw [hTf, div_le_iff₀ (by positivity)]
            rcases le_total A 0 with hA | hA
            · rw [max_eq_right hA, min_eq_left (by linarith)]; simp
            · rw [max_eq_left hA]
              rcases le_total A (2 * D) with h | h
              · rw [min_eq_left h]; nlinarith
              · rw [min_eq_right h]; nlinarith
          obtain ⟨hb0, hb1, hb10, hcucn, hIP, hIG, hτ0, hτ1, hmk⟩ := hP
          have hcr : cr P = P.ce - P.IP - P.IG := rfl
          have hdc : dc P = P.cn - P.cu := rfl
          obtain ⟨h0, hh0⟩ : ∃ x : ℝ, x = 1 - P.b1 * P.IG - P.b0 * P.cn := ⟨_, rfl⟩
          have h0nn : 0 ≤ h0 := by rw [hh0]; linarith
          obtain ⟨h1, hh1⟩ : ∃ g : ℝ → ℝ, ∀ f, g f = 1 + P.b1 * (f - P.ce + P.IP) - P.b0 * (P.cu + f) :=
            ⟨_, fun _ => rfl⟩
          have hh1c : Continuous h1 := by
            have : h1 = fun f => 1 + P.b1 * (f - P.ce + P.IP) - P.b0 * (P.cu + f) := funext hh1
            rw [this]; fun_prop
          have h1anti : ∀ x y, x ≤ y → h1 y ≤ h1 x := by
            intro x y hxy; rw [hh1, hh1]
            linarith [mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hb10)]
          obtain ⟨hh, hhd⟩ : ∃ g : ℝ → ℝ → ℝ → ℝ, ∀ a b f, g a b f = 1 + P.b1 * Ubar P a b f -
              P.b0 * (tauStar P a b f * (P.cu + f) + (1 - tauStar P a b f) * P.cn) := ⟨_, fun _ _ _ => rfl⟩
          -- generic reduction
          have G : ∀ a b H : ℝ, 0 ≤ H → (∀ f, hh a b f ≤ H) → (∀ y < H, ∃ f, y < hh a b f) →
              optProfit P a b = H ^ 2 / (4 * P.b0) := by
            intro a b H hH hub hap
            have key : ∀ p f, P.b0 * profit P a b p f =
                demand P a b p f * (hh a b f - demand P a b p f) := by
              intro p f
              simp only [profit, demand, unitProfit, hhd]; ring
            have hD0 : demand P a b ((1 + P.b1 * Ubar P a b 0) / P.b0) 0 = 0 := by
              simp only [demand]; field_simp; ring
            have hpr0 : profit P a b ((1 + P.b1 * Ubar P a b 0) / P.b0) 0 = 0 := by
              have := key ((1 + P.b1 * Ubar P a b 0) / P.b0) 0
              rw [hD0] at this
              have := mul_eq_zero.mp (this.trans (by ring))
              rcases this with h | h
              · linarith
              · exact h
            unfold optProfit
            apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
            · exact ⟨_, _, _, hD0.symm.le, rfl⟩
            · rintro _ ⟨p, f, hD, rfl⟩
              rw [le_div_iff₀ (by positivity)]
              have := key p f
              have hf := hub f
              linarith [sq_nonneg (H - 2 * demand P a b p f), mul_le_mul_of_nonneg_left hf hD]
            · intro w hw
              rcases lt_or_ge w 0 with hw0 | hw0
              · exact ⟨_, ⟨_, _, hD0.symm.le, rfl⟩, by rw [hpr0]; exact hw0⟩
              · have hw' : w * (4 * P.b0) < H ^ 2 := (lt_div_iff₀ (by positivity)).mp hw
                have hy : Real.sqrt (4 * P.b0 * w) < H := by
                  rw [← Real.sqrt_sq hH]
                  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
                obtain ⟨f, hf⟩ := hap _ hy
                have hs := Real.sqrt_nonneg (4 * P.b0 * w)
                have hsq := Real.sq_sqrt (show 0 ≤ 4 * P.b0 * w by positivity)
                have hDp : demand P a b ((1 + P.b1 * Ubar P a b f - hh a b f / 2) / P.b0) f
                    = hh a b f / 2 := by simp only [demand]; field_simp; ring
                refine ⟨profit P a b ((1 + P.b1 * Ubar P a b f - hh a b f / 2) / P.b0) f,
                  ⟨_, f, by rw [hDp]; linarith, rfl⟩, ?_⟩
                have := key ((1 + P.b1 * Ubar P a b f - hh a b f / 2) / P.b0) f
                rw [hDp] at this
                have h2 : P.b0 * w < P.b0 * profit P a b ((1 + P.b1 * Ubar P a b f - hh a b f / 2) / P.b0) f := by
                  linarith [mul_lt_mul'' hf hf hs hs]
                exact lt_of_mul_lt_mul_left h2 hb0.le
          have Core1 : ∀ a b : ℝ, 0 < a → 0 < b → a < b →
              optProfit P a b = (max h0 (h1 (cr P - ((1 - P.τ0) * a + P.τ0 * b)))) ^ 2 / (4 * P.b0) := by
            intro a b ha hb hab
            obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (1 - P.τ0) * a + P.τ0 * b := ⟨_, rfl⟩
            rw [← hg]
            have hga : a ≤ g := by rw [hg]; linarith [mul_nonneg hτ0 (sub_nonneg.2 hab.le)]
            have hgb : g ≤ b := by rw [hg]; linarith [mul_nonneg (sub_nonneg.2 hτ1) (sub_nonneg.2 hab.le)]
            have hmax : max a b = b := max_eq_right hab.le
            have hmin : min a b = a := min_eq_left hab.le
            have hnab : ¬ b < a := not_lt.mpr hab.le
            have C1 : ∀ f, hh a b f = h0 ∨ (cr P - g ≤ f ∧ hh a b f = h1 f) := by
              intro f
              rw [hhd]; simp only [tauStar, Ubar, hmax, hmin]
              split_ifs with c1 c2 c3
              · left; simp only [UN, hh0]; ring
              · right; exact ⟨by linarith, by simp only [UR, hh1]; ring⟩
              · right
                unfold tauM at c3
                rw [div_le_iff_of_neg (by linarith)] at c3
                exact ⟨by rw [hg]; linarith, by simp only [UR, hh1]; ring⟩
              · left; simp only [UN, hh0]; ring
            have C2 : ∀ f, cr P - g < f → hh a b f = h1 f := by
              intro f hf
              rw [hhd]; simp only [tauStar, Ubar, hmax, hmin]
              split_ifs with c1 c2 c3
              · exfalso; linarith
              · simp only [UR, hh1]; ring
              · simp only [UR, hh1]; ring
              · exfalso; apply c3
                unfold tauM
                rw [div_le_iff_of_neg (by linarith)]
                rw [hg] at hf; linarith
            have C3 : ∀ f, f ≤ cr P - b → hh a b f = h0 := by
              intro f hf
              rw [hhd]; simp only [tauStar, Ubar, hmax, hmin, if_pos hf]
              simp only [UN, hh0]; ring
            apply G
            · exact le_max_of_le_left h0nn
            · intro f
              rcases C1 f with e | ⟨hf, e⟩
              · rw [e]; exact le_max_left _ _
              · rw [e]; exact (h1anti _ _ hf).trans (le_max_right _ _)
            · intro y hy
              rcases lt_max_iff.mp hy with hy | hy
              · exact ⟨cr P - b - 1, by rw [C3 _ (by linarith)]; exact hy⟩
              · have hpos : 0 < P.b0 - P.b1 + 1 := by linarith
                refine ⟨cr P - g + (h1 (cr P - g) - y) / (P.b0 - P.b1 + 1), ?_⟩
                have hδ : 0 < (h1 (cr P - g) - y) / (P.b0 - P.b1 + 1) := div_pos (by linarith) hpos
                rw [C2 _ (by linarith)]
                have e1 : (P.b0 - P.b1 + 1) * ((h1 (cr P - g) - y) / (P.b0 - P.b1 + 1)) = h1 (cr P - g) - y := by
                  field_simp
                have e2 : h1 (cr P - g + (h1 (cr P - g) - y) / (P.b0 - P.b1 + 1)) =
                    h1 (cr P - g) - (P.b0 - P.b1) * ((h1 (cr P - g) - y) / (P.b0 - P.b1 + 1)) := by
                  rw [hh1, hh1]; ring
                rw [e2]; linarith
          have Core2 : ∀ a b : ℝ, 0 < a → 0 < b → b < a →
              optProfit P a b = (h0 + Tf (P.b0 * a - P.b1 * b - P.b0 * (cr P - dc P)) (P.b0 * (a - b))) ^ 2
                / (4 * P.b0) := by
            intro a b ha hb hab
            have hmax : max a b = a := max_eq_left hab.le
            have hmin : min a b = b := min_eq_right hab.le
            have hD : 0 < P.b0 * (a - b) := mul_pos hb0 (by linarith)
            have T0 := keyT (P.b0 * a - P.b1 * b - P.b0 * (cr P - dc P)) (P.b0 * (a - b)) 0 hD le_rfl zero_le_one
            have T1 := keyT (P.b0 * a - P.b1 * b - P.b0 * (cr P - dc P)) (P.b0 * (a - b)) 1 hD zero_le_one le_rfl
            simp only [zero_mul, one_mul] at T0 T1
            have interior : ∀ f, cr P - a < f → f < cr P - b → hh a b f =
                h0 + tauM P a b f * ((P.b0 * a - P.b1 * b - P.b0 * (cr P - dc P)) - tauM P a b f * (P.b0 * (a - b))) := by
              intro f hf1 hf2
              have hfe : f = cr P - a + tauM P a b f * (a - b) := by
                unfold tauM; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]; ring
              rw [hhd]; simp only [tauStar, Ubar, hmax, hmin, if_neg (not_le.mpr hf1), if_neg (not_le.mpr hf2), if_pos hab]
              simp only [UR, hh0]
              rw [hcr] at hfe; rw [hcr, hdc]
              linear_combination (P.b1 - P.b0 * tauM P a b f) * hfe
            have tauM01 : ∀ f, cr P - a < f → f < cr P - b → 0 ≤ tauM P a b f ∧ tauM P a b f ≤ 1 := by
              intro f hf1 hf2
              unfold tauM
              exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
            have right : ∀ f, cr P - b ≤ f → hh a b f = h1 f := by
              intro f hf
              rw [hhd]; simp only [tauStar, Ubar, hmax, hmin, if_neg (show ¬ f ≤ cr P - a by intro h; linarith), if_pos hf]
              simp only [UR, hh1]; ring
            have left : ∀ f, f ≤ cr P - a → hh a b f = h0 := by
              intro f hf
              rw [hhd]; simp only [tauStar, Ubar, hmax, hmin, if_pos hf]
              simp only [UN, hh0]; ring
            have h1b : h1 (cr P - b) = h0 + ((P.b0 * a - P.b1 * b - P.b0 * (cr P - dc P)) - P.b0 * (a - b)) := by
              rw [hh1, hh0, hcr, hdc]; ring
            apply G
            · linarith
            · intro f
              by_cases c1 : f ≤ cr P - a
              · rw [left f c1]; linarith
              by_cases c2 : cr P - b ≤ f
              · rw [right f c2]
                have : h1 f ≤ h1 (cr P - b) := h1anti _ _ c2
                linarith
              rw [not_le] at c1 c2
              rw [interior f c1 c2]
              have := tauM01 f c1 c2
              linarith [keyT (P.b0 * a - P.b1 * b - P.b0 * (cr P - dc P)) (P.b0 * (a - b)) _ hD this.1 this.2]
            · intro y hy
              set A := P.b0 * a - P.b1 * b - P.b0 * (cr P - dc P) with hA
              set D := P.b0 * (a - b) with hDdef
              rcases le_total A 0 with hA0 | hA0
              · refine ⟨cr P - a, ?_⟩
                rw [left _ le_rfl]
                rw [hTf, max_eq_right hA0, min_eq_left (by linarith)] at hy
                simpa using hy
              rcases le_or_gt (2 * D) A with hA2 | hA2
              · refine ⟨cr P - b, ?_⟩
                rw [right _ le_rfl, h1b]
                rw [hTf, max_eq_left hA0, min_eq_right hA2] at hy
                have : 2 * D * (A - 2 * D / 2) / (2 * D) = A - D := by field_simp
                linarith
              · refine ⟨cr P - a + A / (2 * P.b0), ?_⟩
                rw [hTf, max_eq_left hA0, min_eq_left hA2.le] at hy
                rcases eq_or_lt_of_le hA0 with h | hApos
                · rw [← h] at hy ⊢; simp at hy
                  rw [left _ (by simp)]; exact hy
                have hlt : A / (2 * P.b0) < a - b := by
                  rw [div_lt_iff₀ (by positivity)]; linarith
                have hpos : 0 < A / (2 * P.b0) := by positivity
                rw [interior _ (by linarith) (by linarith)]
                have ht : tauM P a b (cr P - a + A / (2 * P.b0)) = A / (2 * D) := by
                  unfold tauM; rw [hDdef]; field_simp; ring
                rw [ht]
                have : A / (2 * D) * (A - A / (2 * D) * D) = A * (A - A / 2) / (2 * D) := by
                  field_simp
                linarith
          have openL : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 < q.2} :=
            (isOpen_lt continuous_const continuous_fst).inter
              ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_fst continuous_snd))
          have openR : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.2 < q.1} :=
            (isOpen_lt continuous_const continuous_fst).inter
              ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst))
          have hc1 : Continuous (fun q : ℝ × ℝ =>
              (max h0 (h1 (cr P - ((1 - P.τ0) * q.1 + P.τ0 * q.2)))) ^ 2 / (4 * P.b0)) := by fun_prop
          have contV : ∀ x ∈ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 ≠ q.2},
              ContinuousWithinAt (fun q : ℝ × ℝ => optProfit P q.1 q.2)
                {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 ≠ q.2} x := by
            intro x hx
            obtain ⟨hx1, hx2, hx3⟩ := hx
            apply ContinuousAt.continuousWithinAt
            rcases lt_or_gt_of_ne hx3 with hlt | hgt
            · have ev : (fun q : ℝ × ℝ => (max h0 (h1 (cr P - ((1 - P.τ0) * q.1 + P.τ0 * q.2)))) ^ 2
                  / (4 * P.b0)) =ᶠ[𝓝 x] (fun q : ℝ × ℝ => optProfit P q.1 q.2) := by
                filter_upwards [openL.mem_nhds ⟨hx1, hx2, hlt⟩] with q hq
                exact (Core1 _ _ hq.1 hq.2.1 hq.2.2).symm
              exact ContinuousAt.congr hc1.continuousAt ev
            · have ev : (fun q : ℝ × ℝ => (h0 + min (max (P.b0 * q.1 - P.b1 * q.2 - P.b0 * (cr P - dc P)) 0)
                  (2 * (P.b0 * (q.1 - q.2))) * ((P.b0 * q.1 - P.b1 * q.2 - P.b0 * (cr P - dc P)) -
                  min (max (P.b0 * q.1 - P.b1 * q.2 - P.b0 * (cr P - dc P)) 0) (2 * (P.b0 * (q.1 - q.2))) / 2)
                  / (2 * (P.b0 * (q.1 - q.2)))) ^ 2 / (4 * P.b0)) =ᶠ[𝓝 x]
                    (fun q : ℝ × ℝ => optProfit P q.1 q.2) := by
                filter_upwards [openR.mem_nhds ⟨hx1, hx2, hgt⟩] with q hq
                rw [← hTf]; exact (Core2 _ _ hq.1 hq.2.1 hq.2.2).symm
              refine ContinuousAt.congr ?_ ev
              have : 0 < 2 * (P.b0 * (x.1 - x.2)) := by
                have := mul_pos hb0 (sub_pos.2 hgt); linarith
              apply ContinuousAt.div_const; apply ContinuousAt.pow; apply ContinuousAt.add continuousAt_const
              exact ContinuousAt.div (by fun_prop) (by fun_prop) this.ne'
          have diag : ∀ γ : ℝ, 0 < γ → ∃ L : ℝ,
              Tendsto (fun q : ℝ × ℝ => optProfit P q.1 q.2) (𝓝[{q | q.1 < q.2}] (γ, γ)) (𝓝 L) ∧
              Tendsto (fun q : ℝ × ℝ => optProfit P q.1 q.2) (𝓝[{q | q.2 < q.1}] (γ, γ)) (𝓝 L) := by
            intro γ hγ
            have hpos : ∀ᶠ q in 𝓝 ((γ, γ) : ℝ × ℝ), 0 < q.1 ∧ 0 < q.2 :=
              ((isOpen_lt continuous_const continuous_fst).inter
                (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨hγ, hγ⟩
            refine ⟨(max h0 (h1 (cr P - γ))) ^ 2 / (4 * P.b0), ?_, ?_⟩
            · have ht := (hc1.tendsto (γ, γ)).mono_left (nhdsWithin_le_nhds (s := {q : ℝ × ℝ | q.1 < q.2}))
              have e : (1 - P.τ0) * γ + P.τ0 * γ = γ := by ring
              simp only [e] at ht
              apply ht.congr'
              filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with q hq hq'
              exact (Core1 _ _ hq.1 hq.2 hq').symm
            · have hlo : Continuous (fun q : ℝ × ℝ => (max h0 (h1 (cr P - q.2))) ^ 2 / (4 * P.b0)) := by
                fun_prop
              have hup : Continuous (fun q : ℝ × ℝ =>
                  (max h0 (h0 + (P.b0 * q.1 - P.b1 * q.2 - P.b0 * (cr P - dc P)))) ^ 2 / (4 * P.b0)) := by
                fun_prop
              have e : h0 + (P.b0 * γ - P.b1 * γ - P.b0 * (cr P - dc P)) = h1 (cr P - γ) := by
                rw [hh1, hh0, hcr, hdc]; ring
              have t1 := (hlo.tendsto (γ, γ)).mono_left (nhdsWithin_le_nhds (s := {q : ℝ × ℝ | q.2 < q.1}))
              have t2 := (hup.tendsto (γ, γ)).mono_left (nhdsWithin_le_nhds (s := {q : ℝ × ℝ | q.2 < q.1}))
              simp only [e] at t2
              refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 t2 ?_ ?_
              · filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with q hq hq'
                show (max h0 (h1 (cr P - q.2))) ^ 2 / (4 * P.b0) ≤ optProfit P q.1 q.2
                rw [Core2 _ _ hq.1 hq.2 hq']
                have hD : 0 < P.b0 * (q.1 - q.2) := mul_pos hb0 (sub_pos.mpr hq')
                have T0 := keyT (P.b0 * q.1 - P.b1 * q.2 - P.b0 * (cr P - dc P)) (P.b0 * (q.1 - q.2)) 0 hD
                  le_rfl zero_le_one
                have T1 := keyT (P.b0 * q.1 - P.b1 * q.2 - P.b0 * (cr P - dc P)) (P.b0 * (q.1 - q.2)) 1 hD
                  zero_le_one le_rfl
                simp only [zero_mul, one_mul] at T0 T1
                have e2 : h1 (cr P - q.2) = h0 + ((P.b0 * q.1 - P.b1 * q.2 - P.b0 * (cr P - dc P)) -
                    P.b0 * (q.1 - q.2)) := by rw [hh1, hh0, hcr, hdc]; ring
                have hm : max h0 (h1 (cr P - q.2)) ≤
                    h0 + Tf (P.b0 * q.1 - P.b1 * q.2 - P.b0 * (cr P - dc P)) (P.b0 * (q.1 - q.2)) :=
                  max_le (by linarith) (by rw [e2]; linarith)
                have hp := pow_le_pow_left₀ (le_max_of_le_left h0nn) hm 2
                exact div_le_div_of_nonneg_right hp (by positivity)
              · filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with q hq hq'
                show optProfit P q.1 q.2 ≤
                  (max h0 (h0 + (P.b0 * q.1 - P.b1 * q.2 - P.b0 * (cr P - dc P)))) ^ 2 / (4 * P.b0)
                rw [Core2 _ _ hq.1 hq.2 hq']
                have hD : 0 < P.b0 * (q.1 - q.2) := mul_pos hb0 (sub_pos.mpr hq')
                have T0 := keyT (P.b0 * q.1 - P.b1 * q.2 - P.b0 * (cr P - dc P)) (P.b0 * (q.1 - q.2)) 0 hD
                  le_rfl zero_le_one
                simp only [zero_mul] at T0
                have := Tle (P.b0 * q.1 - P.b1 * q.2 - P.b0 * (cr P - dc P)) (P.b0 * (q.1 - q.2)) hD
                have hm : h0 + Tf (P.b0 * q.1 - P.b1 * q.2 - P.b0 * (cr P - dc P)) (P.b0 * (q.1 - q.2)) ≤
                    max h0 (h0 + (P.b0 * q.1 - P.b1 * q.2 - P.b0 * (cr P - dc P))) := by
                  rcases le_total (P.b0 * q.1 - P.b1 * q.2 - P.b0 * (cr P - dc P)) 0 with h | h
                  · rw [max_eq_right h] at this; exact le_max_of_le_left (by linarith)
                  · rw [max_eq_left h] at this; exact le_max_of_le_right (by linarith)
                have hp := pow_le_pow_left₀ (by linarith) hm 2
                exact div_le_div_of_nonneg_right hp (by positivity)
          have bK : ∀ x y : ℝ, P.b0 * (x - P.b1 * y / P.b0) = P.b0 * x - P.b1 * y := by
            intro x y; field_simp
          have cΩ1 : ∀ x y, 0 < x → 0 < y → x ≠ y → InOmega1 P x y →
              optProfit P x y = h0 ^ 2 / (4 * P.b0) := by
            intro x y hx hy hne h
            unfold InOmega1 at h
            have h' := mul_le_mul_of_nonneg_left h hb0.le
            rw [bK] at h'
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [max_eq_right hlt.le] at h'
              rw [Core1 _ _ hx hy hlt, max_eq_left]
              have hgy : (1 - P.τ0) * x + P.τ0 * y ≤ y := by
                linarith [mul_nonneg (sub_nonneg.2 hτ1) (sub_nonneg.2 hlt.le)]
              have := mul_le_mul_of_nonneg_left hgy (sub_nonneg.2 hb10)
              rw [hh1, hh0, hcr]; rw [hcr, hdc] at h'
              linarith
            · rw [max_eq_left hgt.le] at h'
              rw [Core2 _ _ hx hy hgt, hTf, max_eq_right (by linarith),
                min_eq_left (by have := mul_pos hb0 (sub_pos.2 hgt); linarith)]
              simp
          have cΩ3 : ∀ x y, 0 < x → 0 < y → InOmega3 P x y →
              optProfit P x y = (h0 + ((P.b0 - P.b1) * y - P.b0 * (cr P - dc P))) ^ 2 / (4 * P.b0) ∧
              0 ≤ h0 + ((P.b0 - P.b1) * y - P.b0 * (cr P - dc P)) := by
            intro x y hx hy h
            obtain ⟨hyx, h⟩ := h
            have h' := mul_le_mul_of_nonneg_left h hb0.le
            have e : P.b0 * ((2 - P.b1 / P.b0) * y - x) = 2 * P.b0 * y - P.b1 * y - P.b0 * x := by
              field_simp
            rw [e] at h'
            have hD := mul_pos hb0 (sub_pos.2 hyx)
            have hA2 : 2 * (P.b0 * (x - y)) ≤ P.b0 * x - P.b1 * y - P.b0 * (cr P - dc P) := by linarith
            refine ⟨?_, by linarith⟩
            rw [Core2 _ _ hx hy hyx, hTf, max_eq_left (by linarith), min_eq_right hA2]
            have hD2 : (2 * (P.b0 * (x - y))) ≠ 0 := (by linarith : 0 < 2 * (P.b0 * (x - y))).ne'
            rw [mul_div_right_comm (2 * (P.b0 * (x - y))), div_self hD2, one_mul]; ring
          have mono2 : ∀ x y x' y' : ℝ, 0 < x → 0 < y → x < y → 0 < x' → 0 < y' → x' < y' →
              (1 - P.τ0) * x + P.τ0 * y ≤ (1 - P.τ0) * x' + P.τ0 * y' →
              optProfit P x y ≤ optProfit P x' y' := by
            intro x y x' y' hx hy hxy hx' hy' hxy' hle
            rw [Core1 _ _ hx hy hxy, Core1 _ _ hx' hy' hxy']
            have hm := max_le_max (le_refl h0) (h1anti _ _ (sub_le_sub_left hle (cr P)))
            have hp := pow_le_pow_left₀ (le_max_of_le_left h0nn) hm 2
            exact div_le_div_of_nonneg_right hp (by positivity)
          intro S V R T
          refine ⟨fun x hx _ _ _ _ _ => contV x hx, fun x hx _ _ _ _ _ => contV x hx,
            fun γ hγ _ _ => diag γ hγ, ?_, ?_⟩
          · intro γG hγG
            refine ⟨?_, ?_, ?_⟩
            · intro a ha b hb _
              show optProfit P a γG ≤ optProfit P b γG
              rw [cΩ1 _ _ ha.1 hγG ha.2.1 ha.2.2, cΩ1 _ _ hb.1 hγG hb.2.1 hb.2.2]
            · intro a ha b hb hab
              exact mono2 _ _ _ _ ha.1 hγG ha.2.2.1 hb.1 hγG hb.2.2.1
                (by linarith [mul_le_mul_of_nonneg_left hab (sub_nonneg.2 hτ1)])
            · intro a ha b hb _
              show optProfit P a γG ≤ optProfit P b γG
              rw [(cΩ3 _ _ ha.1 hγG ha.2.2).1, (cΩ3 _ _ hb.1 hγG hb.2.2).1]
          · intro γP hγP
            refine ⟨?_, ?_, ?_⟩
            · intro a ha b hb _
              show optProfit P γP a ≤ optProfit P γP b
              rw [cΩ1 _ _ hγP ha.1 ha.2.1.symm ha.2.2, cΩ1 _ _ hγP hb.1 hb.2.1.symm hb.2.2]
            · intro a ha b hb hab
              exact mono2 _ _ _ _ hγP ha.1 ha.2.2.1 hγP hb.1 hb.2.2.1
                (by linarith [mul_le_mul_of_nonneg_left hab hτ0])
            · intro a ha b hb hab
              show optProfit P γP a ≤ optProfit P γP b
              obtain ⟨e1, n1⟩ := cΩ3 _ _ hγP ha.1 ha.2.2
              obtain ⟨e2, n2⟩ := cΩ3 _ _ hγP hb.1 hb.2.2
              rw [e1, e2]
              have hm : h0 + ((P.b0 - P.b1) * a - P.b0 * (cr P - dc P)) ≤
                  h0 + ((P.b0 - P.b1) * b - P.b0 * (cr P - dc P)) := by
                linarith [mul_le_mul_of_nonneg_left hab (sub_nonneg.2 hb10)]
              have hp := pow_le_pow_left₀ n1 hm 2
              exact div_le_div_of_nonneg_right hp (by positivity)
