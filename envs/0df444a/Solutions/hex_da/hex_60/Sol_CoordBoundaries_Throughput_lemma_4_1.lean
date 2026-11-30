-- Prove2me | solution 1 for CoordBoundaries.Throughput.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:02:13.758335+00:00
-- url     : https://prove2.me/submissions/219c6d04-123f-4a9f-8167-cd31e5d93e72

import Mathlib
import Definitions.hex_f6.hex_a7.Def_CoordBoundaries_Throughput_StageLP


open Classical

namespace CoordBoundaries.Throughput
namespace L41

noncomputable def phiF (h : ℕ) (t : ℝ) : ℝ :=
  (Finset.range (h + 1)).sup' Finset.nonempty_range_add_one
    (fun ℓ => 2 * ((ℓ : ℝ) / h) * t - ((ℓ : ℝ) / h) ^ 2)

theorem phiF_nonneg (h : ℕ) (t : ℝ) : 0 ≤ phiF h t := by
  unfold phiF
  have := Finset.le_sup' (s := Finset.range (h + 1))
    (fun ℓ : ℕ => 2 * ((ℓ : ℝ) / h) * t - ((ℓ : ℝ) / h) ^ 2) (b := 0) (by simp)
  refine le_trans ?_ this; simp

theorem phiF_le_sq (h : ℕ) (t : ℝ) : phiF h t ≤ t ^ 2 := by
  unfold phiF
  apply Finset.sup'_le
  intro ℓ _
  nlinarith [sq_nonneg (t - (ℓ : ℝ) / h)]

theorem phiF_ge (h : ℕ) (hh : 1 ≤ h) (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    t ^ 2 - 1 / (h : ℝ) ^ 2 ≤ phiF h t := by
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh
  set ℓ := ⌊t * h⌋₊ with hℓ
  have hl1 : (ℓ : ℝ) ≤ t * h := Nat.floor_le (by positivity)
  have hl2 : t * h < ℓ + 1 := Nat.lt_floor_add_one _
  have hlh : ℓ ≤ h := by
    have : t * h ≤ h := by nlinarith
    exact Nat.floor_le_of_le (by simpa using this) |>.trans (le_refl _) |> fun x => by
      exact_mod_cast (Nat.floor_le_of_le (by linarith : t * (h:ℝ) ≤ (h:ℕ)))
  have hmem : ℓ ∈ Finset.range (h + 1) := Finset.mem_range.mpr (by omega)
  have key := Finset.le_sup' (s := Finset.range (h + 1))
    (fun ℓ : ℕ => 2 * ((ℓ : ℝ) / h) * t - ((ℓ : ℝ) / h) ^ 2) hmem
  unfold phiF
  refine le_trans ?_ key
  set a := (ℓ : ℝ) / h
  have ha1 : a ≤ t := by rw [div_le_iff₀ hpos]; linarith
  have ha2 : t - a < 1 / h := by
    have : t < ((ℓ:ℝ) + 1) / h := by rw [lt_div_iff₀ hpos]; linarith
    rw [add_div] at this; linarith
  have hd : (t - a) ^ 2 ≤ (1 / (h:ℝ)) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith) ha2.le
  rw [div_pow, one_pow] at hd
  nlinarith

variable {I : Instance} (P : Partition I.T)


noncomputable def Sm (h : ℕ) (y : Marg I P) : ℝ := ∑ j, ∑ k, phiF h (y j k)

noncomputable def Qn (y : Marg I P) : ℝ := ∑ j, ∑ k, (y j k) ^ 2
noncomputable def mid (a b : Marg I P) : Marg I P := fun j k => (a j k + b j k) / 2

theorem PhiHat_eq (q : ℕ) (y : Marg I P) :
    P.PhiHat q y = P.margF y - eta q * Sm P (P.hGrid q) y := rfl

theorem Sm_nonneg (h : ℕ) (y : Marg I P) : 0 ≤ Sm P h y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => phiF_nonneg _ _

theorem Sm_le (h : ℕ) (y : Marg I P) : Sm P h y ≤ Qn P y :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => phiF_le_sq _ _

theorem margF_mid (a b : Marg I P) : P.margF (mid P a b) = (P.margF a + P.margF b) / 2 := by
  simp only [Partition.margF, mid, Finset.sum_div, ← Finset.sum_add_distrib, add_div]

theorem Qn_mid (a b : Marg I P) :
    Qn P (mid P a b) = (Qn P a + Qn P b) / 2 - P.sqDist a b / 4 := by
  have : Qn P (mid P a b) = ∑ j, ∑ k, (((a j k) ^ 2 + (b j k) ^ 2) / 2 - (b j k - a j k) ^ 2 / 4) := by
    unfold Qn mid; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_; ring
  rw [this]
  simp only [Qn, Partition.sqDist, add_div, Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem Sm_ge (q : ℕ) (hq : 100 ≤ q) (y : Marg I P) (hy0 : ∀ j k, 0 ≤ y j k)
    (hy1 : ∀ j k, y j k ≤ 1) :
    Qn P y - gammaP q ^ 2 / 16 ≤ Sm P (P.hGrid q) y := by
  have hγ : 0 < gammaP q := by
    unfold gammaP eta; have : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    exact div_pos (div_pos one_pos this) (by norm_num)
  by_cases hd : P.dy = 0
  · have : I.n = 0 ∨ P.len = 0 := Nat.mul_eq_zero.mp hd
    have hz : Qn P y = 0 ∧ Sm P (P.hGrid q) y = 0 := by
      rcases this with h | h
      · exact ⟨Finset.sum_eq_zero (fun j _ => absurd j.2 (by omega)),
          Finset.sum_eq_zero (fun j _ => absurd j.2 (by omega))⟩
      · exact ⟨Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun k _ => absurd k.2 (by omega))),
          Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun k _ => absurd k.2 (by omega)))⟩
    rw [hz.1, hz.2]; have := sq_nonneg (gammaP q); linarith
  · have hdy : (1 : ℝ) ≤ P.dy := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
    have hceil : 4 * (P.dy : ℝ) / gammaP q ≤ P.hGrid q := Nat.le_ceil _
    have h4 : 4 * (P.dy : ℝ) ≤ gammaP q * P.hGrid q := by
      rw [div_le_iff₀ hγ] at hceil; linarith
    have hh1 : 1 ≤ P.hGrid q := by
      have : (0:ℝ) < P.hGrid q := by nlinarith
      exact_mod_cast this
    have hH : (0:ℝ) < P.hGrid q := by exact_mod_cast hh1
    have hsum : Qn P y - (P.dy : ℝ) / (P.hGrid q : ℝ) ^ 2 ≤ Sm P (P.hGrid q) y := by
      have : Qn P y - ∑ j : Fin I.n, ∑ k : Fin P.len, 1 / (P.hGrid q : ℝ) ^ 2 ≤ Sm P (P.hGrid q) y := by
        unfold Qn Sm
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum; intro j _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum; intro k _
        exact phiF_ge _ hh1 _ (hy0 j k) (hy1 j k)
      have e : ∑ j : Fin I.n, ∑ k : Fin P.len, 1 / (P.hGrid q : ℝ) ^ 2 = (P.dy : ℝ) / (P.hGrid q : ℝ) ^ 2 := by
        simp [Partition.dy, div_eq_mul_inv]; ring
      linarith
    have hb : (P.dy : ℝ) / (P.hGrid q : ℝ) ^ 2 ≤ gammaP q ^ 2 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

end L41
end CoordBoundaries.Throughput


open Classical

namespace CoordBoundaries.Throughput
namespace L41

variable {I : Instance} (P : Partition I.T)

theorem eta_pos (q : ℕ) (hq : 100 ≤ q) : 0 < eta q := by
  unfold eta; have : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact div_pos one_pos this

theorem eta_le (q : ℕ) (hq : 100 ≤ q) : eta q ≤ 1 / 100 := by
  unfold eta; have : (100:ℝ) ≤ q := by exact_mod_cast hq
  exact one_div_le_one_div_of_le (by norm_num) this

theorem gamma_pos (q : ℕ) (hq : 100 ≤ q) : 0 < gammaP q := by
  unfold gammaP; have := eta_pos q hq; positivity

theorem gamma_le (q : ℕ) (hq : 100 ≤ q) : gammaP q ≤ 1 / 10000 := by
  unfold gammaP; have := eta_le q hq; linarith

theorem Qn_le_margF (y : Marg I P) (h01 : ∀ j k, 0 ≤ y j k ∧ y j k ≤ 1) : Qn P y ≤ P.margF y :=
  Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
    have := h01 j k; nlinarith

theorem margF_nonneg (y : Marg I P) (h01 : ∀ j k, 0 ≤ y j k ∧ y j k ≤ 1) : 0 ≤ P.margF y :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => (h01 j k).1


theorem PhiHat_ge (q : ℕ) (hq : 100 ≤ q) (y : Marg I P) (h01 : ∀ j k, 0 ≤ y j k ∧ y j k ≤ 1) :
    (1 - eta q) * P.margF y ≤ P.PhiHat q y := by
  rw [PhiHat_eq]
  have h1 := Sm_le P (P.hGrid q) y
  have h2 := Qn_le_margF P y h01
  have he := eta_pos q hq
  nlinarith

theorem PhiHat_le (q : ℕ) (hq : 100 ≤ q) (y : Marg I P) : P.PhiHat q y ≤ P.margF y := by
  rw [PhiHat_eq]
  have := Sm_nonneg P (P.hGrid q) y
  have := eta_pos q hq
  nlinarith


theorem decrement (q : ℕ) (hq : 100 ≤ q) (a b : Marg I P)
    (ha : ∀ j k, 0 ≤ a j k ∧ a j k ≤ 1) (hb : ∀ j k, 0 ≤ b j k ∧ b j k ≤ 1)
    (hmax : P.PhiHat q (mid P a b) ≤ P.PhiHat q a) :
    eta q / 2 * P.sqDist a b - 2 * eta q * (gammaP q ^ 2 / 16) ≤ P.PhiHat q a - P.PhiHat q b := by
  have he := eta_pos q hq
  rw [PhiHat_eq, PhiHat_eq] at *
  have hm1 := Sm_le P (P.hGrid q) (mid P a b)
  have hSa := Sm_ge P q hq a (fun j k => (ha j k).1) (fun j k => (ha j k).2)
  have hSb := Sm_ge P q hq b (fun j k => (hb j k).1) (fun j k => (hb j k).2)
  rw [margF_mid] at hmax
  rw [Qn_mid] at hm1
  have e1 := mul_le_mul_of_nonneg_left hm1 he.le
  have e2 := mul_le_mul_of_nonneg_left hSa he.le
  have e3 := mul_le_mul_of_nonneg_left hSb he.le
  nlinarith


theorem stop_abstract (q : ℕ) (hq : 100 ≤ q) (Qs : ℕ → Set (Marg I P))
    (hmono : ∀ i, Qs (i + 1) ⊆ Qs i)
    (hconv : ∀ i a b, a ∈ Qs i → b ∈ Qs i → mid P a b ∈ Qs i)
    (h01 : ∀ i y, y ∈ Qs i → ∀ j k, 0 ≤ y j k ∧ y j k ≤ 1)
    (hFn : ∀ i y, y ∈ Qs i → P.margF y ≤ I.n)
    (hF1 : ∀ i y, y ∈ Qs i → 1 ≤ P.margF y ∨ y = 0)
    (y : ℕ → Marg I P)
    (hrun : ∀ i ≤ ⌊(4 * I.n : ℝ) / (eta q * gammaP q)⌋₊ + 1,
      y i ∈ Qs i ∧ ∀ y' ∈ Qs i, P.PhiHat q y' ≤ P.PhiHat q (y i)) :
    ∃ i < ⌊(4 * I.n : ℝ) / (eta q * gammaP q)⌋₊ + 1,
      P.sqDist (y i) (y (i + 1)) ≤ gammaP q * P.margF (y (i + 1)) := by
  set M := ⌊(4 * I.n : ℝ) / (eta q * gammaP q)⌋₊ + 1 with hM
  have he := eta_pos q hq; have hel := eta_le q hq
  have hg := gamma_pos q hq; have hgl := gamma_le q hq
  by_contra hcon
  push Not at hcon

  have step : ∀ i < M, eta q * gammaP q / 4 ≤ P.PhiHat q (y i) - P.PhiHat q (y (i + 1)) := by
    intro i hi
    obtain ⟨hyi, hmaxi⟩ := hrun i hi.le
    obtain ⟨hyi1, _⟩ := hrun (i + 1) (by omega)
    have hyi1' : y (i + 1) ∈ Qs i := hmono i hyi1
    have hfail := hcon i hi
    have hdec := decrement P q hq (y i) (y (i + 1)) (h01 i _ hyi) (h01 i _ hyi1')
      (hmaxi _ (hconv i _ _ hyi hyi1'))
    rcases hF1 (i + 1) _ hyi1 with hF | hz
    · have : gammaP q ≤ gammaP q * P.margF (y (i + 1)) := by nlinarith
      have h2 : eta q * gammaP q ^ 2 ≤ eta q * gammaP q / 10000 := by
        have := mul_le_mul_of_nonneg_left hgl (mul_nonneg he.le hg.le)
        nlinarith
      nlinarith
    ·
      rcases hF1 i _ hyi with hF' | hz'
      · have hz0 : P.PhiHat q (y (i + 1)) ≤ 0 := by
          have := PhiHat_le P q hq (y (i + 1))
          rw [hz] at this ⊢; simpa [Partition.margF] using this
        have := PhiHat_ge P q hq (y i) (h01 i _ hyi)
        have h3 : eta q * gammaP q ≤ 1 / 100 * (1 / 10000) :=
          mul_le_mul hel hgl hg.le (by norm_num)
        nlinarith
      · exfalso
        rw [hz, hz'] at hfail
        simp [Partition.sqDist, Partition.margF] at hfail
  have tele : ∀ i ≤ M, (i : ℝ) * (eta q * gammaP q / 4) ≤ P.PhiHat q (y 0) - P.PhiHat q (y i) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := step i (by omega)
      push_cast; linarith
  have hT := tele M le_rfl
  obtain ⟨hy0, _⟩ := hrun 0 (by omega)
  obtain ⟨hyM, _⟩ := hrun M le_rfl
  have h0 := PhiHat_le P q hq (y 0)
  have hn := hFn 0 _ hy0
  have hM0 := PhiHat_ge P q hq (y M) (h01 M _ hyM)
  have hFM := margF_nonneg P (y M) (h01 M _ hyM)
  have hlt : (4 * I.n : ℝ) / (eta q * gammaP q) < M := by
    rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  rw [div_lt_iff₀ (mul_pos he hg)] at hlt
  nlinarith


theorem lower_abstract (q : ℕ) (hq : 100 ≤ q) (Qs : ℕ → Set (Marg I P)) (yO : Marg I P)
    (hyO : ∀ i, yO ∈ Qs i) (hyO01 : ∀ j k, yO j k = 0 ∨ yO j k = 1) (c : ℝ)
    (hc : c ≤ P.margF yO) (y : ℕ → Marg I P) (M : ℕ)
    (hrun : ∀ i ≤ M, y i ∈ Qs i ∧ ∀ y' ∈ Qs i, P.PhiHat q y' ≤ P.PhiHat q (y i)) :
    ∀ i ≤ M, (1 - eta q) * c ≤ P.margF (y i) := by
  intro i hi
  have h01 : ∀ j k, 0 ≤ yO j k ∧ yO j k ≤ 1 := fun j k => by
    rcases hyO01 j k with h | h <;> rw [h] <;> norm_num
  have h1 := PhiHat_ge P q hq yO h01
  have h2 := (hrun i hi).2 yO (hyO i)
  have h3 := PhiHat_le P q hq (y i)
  have he := eta_le q hq
  have : (1 - eta q) * c ≤ (1 - eta q) * P.margF yO := mul_le_mul_of_nonneg_left hc (by linarith)
  linarith

end L41
end CoordBoundaries.Throughput


open Classical

namespace CoordBoundaries.Throughput
namespace L41

variable {I : Instance} (P : Partition I.T)

theorem stage_mono (K Δ q : ℕ) (Hs Hs' : List (Fin P.len → Finset (Fin I.n)))
    (h : ∀ H ∈ Hs, H ∈ Hs') : P.StageSet K Δ q Hs' ⊆ P.StageSet K Δ q Hs := by
  intro y ⟨h1, h2, h3⟩
  exact ⟨h1, h2, fun H hH => h3 H (h H hH)⟩

theorem copy_01 (K : ℕ) (y : Marg I P) (x : Fin P.len → Finset (Fin I.n) → ℝ)
    (hx : P.IsCopy K y x) (j : Fin I.n) (k : Fin P.len) : 0 ≤ y j k ∧ y j k ≤ 1 := by
  obtain ⟨h0, -, h1, hy⟩ := hx
  rw [← hy j k]
  refine ⟨Finset.sum_nonneg fun C _ => h0 k C, ?_⟩
  rw [← h1 k]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun C _ _ => h0 k C)

theorem stage_01 (K Δ q : ℕ) (Hs) (y : Marg I P) (hy : y ∈ P.StageSet K Δ q Hs) :
    ∀ j k, 0 ≤ y j k ∧ y j k ≤ 1 := by
  obtain ⟨-, ⟨x, hx⟩, -⟩ := hy
  exact copy_01 P K y x hx

theorem stage_Fn (K Δ q : ℕ) (Hs) (y : Marg I P) (hy : y ∈ P.StageSet K Δ q Hs) :
    P.margF y ≤ I.n := by
  obtain ⟨⟨hj, -, -⟩, -, -⟩ := hy
  unfold Partition.margF
  calc ∑ j, ∑ k, y j k ≤ ∑ _j : Fin I.n, (1 : ℝ) := Finset.sum_le_sum fun j _ => hj j
    _ = I.n := by simp

theorem stage_F1 (K Δ q : ℕ) (hq : 100 ≤ q) (Hs) (y : Marg I P) (hy : y ∈ P.StageSet K Δ q Hs) :
    1 ≤ P.margF y ∨ y = 0 := by
  obtain ⟨⟨-, -, hd⟩, ⟨x, hx⟩, -⟩ := hy
  by_cases hK : K = 0
  · right; funext j k
    obtain ⟨-, hs, -, hyx⟩ := hx
    rw [← hyx j k]
    apply Finset.sum_eq_zero
    intro C hC
    rw [Finset.mem_filter] at hC
    have : C ∈ P.configs K k := hC.1
    simp only [Partition.configs, Partition.IsConfig, Finset.mem_filter] at this
    have hc := this.2.1
    rw [hK, Nat.le_zero, Finset.card_eq_zero] at hc
    rw [hc] at hC; simp at hC
  by_cases hl : P.len = 0
  · right; funext j k; exact absurd k.2 (by omega)
  left
  have hS : 1 ≤ P.numSuper := by
    unfold Partition.numSuper
    apply Finset.card_pos.mpr
    exact ⟨P.sb ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hq' : (100 : ℝ) ≤ q := by exact_mod_cast hq
  have : (K : ℝ) * P.numSuper / eta q ^ 8 = K * P.numSuper * (q : ℝ) ^ 8 := by
    unfold eta; field_simp
  rw [this] at hd
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have hS1 : (1 : ℝ) ≤ P.numSuper := by exact_mod_cast hS
  have hq8 : (1 : ℝ) ≤ (q : ℝ) ^ 8 := one_le_pow₀ (by linarith)
  have : (1 : ℝ) ≤ K * P.numSuper := by nlinarith
  nlinarith

theorem consistent_mid {St : Fin P.len → Finset (Finset (Fin I.n))}
    {μa μb μ : Fin P.len → Finset (Fin I.n) → ℝ} {πa πb : Finset (Fin P.len) → Tuple I P → ℝ}
    (ha : Consistent St μa πa) (hb : Consistent St μb πb)
    (hμ : ∀ B A, μ B A = (μa B A + μb B A) / 2) :
    Consistent St μ (fun U C => (πa U C + πb U C) / 2) where
  nonneg U C := by have := ha.nonneg U C; have := hb.nonneg U C; linarith
  supp U C h := by rw [ha.supp U C h, hb.supp U C h]; norm_num
  norm U h1 h2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ha.norm U h1 h2, hb.norm U h1 h2]; norm_num
  marg U V h1 h2 h3 D hD := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ha.marg U V h1 h2 h3 D hD,
      hb.marg U V h1 h2 h3 D hD]
  single B A hA := by rw [ha.single B A hA, hb.single B A hA, hμ]

theorem copy_mid (K : ℕ) (a b : Marg I P) (xa xb : Fin P.len → Finset (Fin I.n) → ℝ)
    (ha : P.IsCopy K a xa) (hb : P.IsCopy K b xb) :
    P.IsCopy K (mid P a b) (fun k C => (xa k C + xb k C) / 2) := by
  obtain ⟨a0, as, a1, ay⟩ := ha
  obtain ⟨b0, bs, b1, by'⟩ := hb
  refine ⟨fun k C => by have := a0 k C; have := b0 k C; linarith,
    fun k C h => by show (xa k C + xb k C) / 2 = 0; rw [as k C h, bs k C h]; norm_num,
    fun k => by rw [← Finset.sum_div, Finset.sum_add_distrib, a1, b1]; norm_num,
    fun j k => by rw [← Finset.sum_div, Finset.sum_add_distrib, ay, by']; rfl⟩

theorem stage_mid (K Δ q : ℕ) (Hs) (a b : Marg I P) (ha : a ∈ P.StageSet K Δ q Hs)
    (hb : b ∈ P.StageSet K Δ q Hs) : mid P a b ∈ P.StageSet K Δ q Hs := by
  obtain ⟨⟨aj, ad1, ad2⟩, ⟨xa, hxa⟩, ah⟩ := ha
  obtain ⟨⟨bj, bd1, bd2⟩, ⟨xb, hxb⟩, bh⟩ := hb
  refine ⟨⟨fun j => ?_, ?_, ?_⟩, ⟨_, copy_mid P K a b xa xb hxa hxb⟩, fun H hH => ?_⟩
  · have := aj j; have := bj j
    simp only [mid, ← Finset.sum_div, Finset.sum_add_distrib]; linarith
  · rw [margF_mid]; linarith
  · rw [margF_mid]; linarith
  · obtain ⟨xa', hxa', πa, hπa⟩ := ah H hH
    obtain ⟨xb', hxb', πb, hπb⟩ := bh H hH
    refine ⟨_, copy_mid P K a b xa' xb' hxa' hxb', _, consistent_mid P hπa hπb ?_⟩
    intro B A
    simp only [Partition.stateMassOf, ← Finset.sum_div, Finset.sum_add_distrib]

end L41
end CoordBoundaries.Throughput


open Classical

namespace CoordBoundaries.Throughput
namespace L41

variable {I : Instance} (P : Partition I.T)

theorem execIn_unique (hI : I.Valid) (j : Fin I.n) (S : ℝ) (k k' : Fin P.len)
    (h : P.ExecIn k j S) (h' : P.ExecIn k' j S) : k = k' := by
  have hp : (0 : ℝ) < I.p j := by exact_mod_cast (hI j).1
  have key : ∀ a b : Fin P.len, a < b → P.ExecIn a j S → P.ExecIn b j S → False := by
    intro a b hab ha hb
    have : P.hi a ≤ P.lo b := by
      unfold Partition.hi Partition.lo
      apply P.pt_mono.monotone
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hab
    have : (P.hi a : ℝ) ≤ P.lo b := by exact_mod_cast this
    unfold Partition.ExecIn at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy k k' with hl | he | hl
  · exact (key _ _ hl h h').elim
  · exact he
  · exact (key _ _ hl h' h).elim


noncomputable def CO (O : Sched I) (k : Fin P.len) : Finset (Fin I.n) :=
  (scheduled O).filter fun j => ∃ (i : Fin I.m) (S : ℝ), O j = some (i, S) ∧ P.ExecIn k j S

theorem mem_CO {O : Sched I} {k : Fin P.len} {j : Fin I.n} :
    j ∈ CO P O k ↔ ∃ (i : Fin I.m) (S : ℝ), O j = some (i, S) ∧ P.ExecIn k j S := by
  unfold CO scheduled
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  rintro ⟨i, S, h, -⟩; simp [h]

theorem CO_unique (hI : I.Valid) {O : Sched I} {k k' : Fin P.len} {j : Fin I.n}
    (h : j ∈ CO P O k) (h' : j ∈ CO P O k') : k = k' := by
  obtain ⟨i, S, hO, hE⟩ := (mem_CO P).1 h
  obtain ⟨i', S', hO', hE'⟩ := (mem_CO P).1 h'
  rw [hO] at hO'; cases hO'
  exact execIn_unique P hI j S k k' hE hE'

theorem CO_config (hI : I.Valid) (q Δ K : ℕ) (O : Sched I) (hO : P.Certifies q Δ K O)
    (k : Fin P.len) : CO P O k ∈ P.configs K k := by
  obtain ⟨hF, -, -, hel, hcard, -⟩ := hO
  simp only [Partition.configs, Partition.IsConfig, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hcard k, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, S, hOj, hE⟩ := (mem_CO P).1 hj
    obtain ⟨k', hE', hEl⟩ := hel j i S hOj
    rwa [execIn_unique P hI j S k k' hE hE']
  · refine ⟨fun j => if j ∈ CO P O k then O j else none, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
    · intro j i S h
      simp only at h
      split_ifs at h
      · exact hF.1 j i S h
    · intro j j' i S S' hne h h'
      simp only at h h'
      split_ifs at h h'
      exact hF.2 j j' i S S' hne h h'
    · ext j
      simp only [scheduled, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · obtain ⟨i, S, hOj, -⟩ := (mem_CO P).1 h; simp [hOj, h]
      · simp [h]
    · intro j i S h
      simp only at h
      split_ifs at h with hj
      obtain ⟨i', S', hOj, hE⟩ := (mem_CO P).1 hj
      rw [h] at hOj; cases hOj; exact hE

noncomputable def xO (O : Sched I) : Fin P.len → Finset (Fin I.n) → ℝ :=
  fun k C => if C = CO P O k then 1 else 0

noncomputable def yO (O : Sched I) : Marg I P := fun j k => if j ∈ CO P O k then 1 else 0

theorem copy_O (hI : I.Valid) (q Δ K : ℕ) (O : Sched I) (hO : P.Certifies q Δ K O) :
    P.IsCopy K (yO P O) (xO P O) := by
  have hc := CO_config P hI q Δ K O hO
  refine ⟨fun k C => by unfold xO; split_ifs <;> norm_num, fun k C h => ?_, fun k => ?_,
    fun j k => ?_⟩
  · unfold xO; rw [if_neg]; rintro rfl; exact h (hc k)
  · unfold xO; rw [Finset.sum_ite_eq']; simp [hc k]
  · unfold xO yO; rw [Finset.sum_ite_eq']; simp [Finset.mem_filter, hc k]

theorem margF_yO (hI : I.Valid) (q Δ K : ℕ) (O : Sched I) (hO : P.Certifies q Δ K O) :
    P.margF (yO P O) = ((scheduled O).card : ℝ) := by
  obtain ⟨-, hal, -⟩ := hO
  have hrow : ∀ j, ∑ k, yO P O j k = if j ∈ scheduled O then 1 else 0 := by
    intro j
    by_cases hs : j ∈ scheduled O
    · rw [if_pos hs]
      have : (O j).isSome := by simpa [scheduled] using hs
      obtain ⟨⟨i, S⟩, hOj⟩ := Option.isSome_iff_exists.mp this
      obtain ⟨k0, hk0⟩ := hal j i S hOj
      have hm : j ∈ CO P O k0 := (mem_CO P).2 ⟨i, S, hOj, hk0⟩
      unfold yO
      rw [Finset.sum_eq_single k0]
      · simp [hm]
      · intro b _ hb; rw [if_neg]; intro hb'; exact hb (CO_unique P hI hb' hm)
      · simp
    · rw [if_neg hs]
      apply Finset.sum_eq_zero; intro k _
      unfold yO; rw [if_neg]; intro h
      exact hs (Finset.mem_of_mem_filter _ h)
  unfold Partition.margF
  simp only [hrow]
  rw [Finset.sum_boole]
  congr 2; ext j; simp

theorem yO_01 (O : Sched I) : ∀ j k, yO P O j k = 0 ∨ yO P O j k = 1 := by
  intro j k; unfold yO; split_ifs <;> simp

noncomputable def tO (O : Sched I) (H : Fin P.len → Finset (Fin I.n)) : Tuple I P :=
  fun B => CO P O B ∩ H B

theorem restrict_restrict (U V : Finset (Fin P.len)) (hVU : V ⊆ U) (t : Tuple I P) :
    restrictT V (restrictT U t) = restrictT V t := by
  funext B; unfold restrictT; split_ifs with h1 h2 <;> first | rfl | exact absurd (hVU h1) h2

theorem tO_mem (hI : I.Valid) (O : Sched I) (H : Fin P.len → Finset (Fin I.n))
    (U : Finset (Fin P.len)) : restrictT U (tO P O H) ∈ Omega (fun B => (H B).powerset) U := by
  unfold Omega
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun B hB => by simp [restrictT, hB], fun B hB => ?_, fun B hB B' hB' hne => ?_⟩
  · simp [restrictT, hB, tO]
  · simp only [restrictT, hB, hB', if_true, tO]
    rw [Finset.disjoint_left]
    intro j h1 h2
    exact hne (CO_unique P hI (Finset.mem_of_mem_inter_left h1) (Finset.mem_of_mem_inter_left h2))

theorem consistent_O (hI : I.Valid) (q Δ K : ℕ) (O : Sched I) (hO : P.Certifies q Δ K O)
    (H : Fin P.len → Finset (Fin I.n)) :
    Consistent (fun B => (H B).powerset) (P.stateMassOf K (xO P O) H)
      (fun U C => if C = restrictT U (tO P O H) then 1 else 0) where
  nonneg U C := by split_ifs <;> norm_num
  supp U C h := by rw [if_neg]; rintro rfl; exact h (tO_mem P hI O H U)
  norm U _ _ := by rw [Finset.sum_ite_eq']; simp [tO_mem P hI O H U]
  marg U V _ hVU _ D _ := by
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter, tO_mem P hI O H U, true_and,
      restrict_restrict P U V hVU.subset]
    split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1
  single B A _ := by
    have hc := CO_config P hI q Δ K O hO
    unfold Partition.stateMassOf xO
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter, hc B, true_and]
    have : singleT B A = restrictT {B} (tO P O H) ↔ CO P O B ∩ H B = A := by
      constructor
      · intro h; have := congrFun h B; simp [singleT, restrictT, tO] at this; exact this.symm
      · intro h; funext B'; by_cases hB : B' = B
        · subst hB; simp [singleT, restrictT, tO, h]
        · simp [singleT, restrictT, hB]
    by_cases h : CO P O B ∩ H B = A
    · rw [if_pos (this.2 h), if_pos h]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

theorem yO_mem (hI : I.Valid) (q Δ K : ℕ) (O : Sched I) (hO : P.Certifies q Δ K O) (Hs) :
    yO P O ∈ P.StageSet K Δ q Hs := by
  have hcp := copy_O P hI q Δ K O hO
  have hF := margF_yO P hI q Δ K O hO
  have hO' := hO
  obtain ⟨-, -, -, -, -, hd1, hd2⟩ := hO'
  refine ⟨⟨fun j => ?_, by rw [hF]; exact hd1, by rw [hF]; exact hd2⟩, ⟨_, hcp⟩,
    fun H _ => ⟨_, hcp, _, consistent_O P hI q Δ K O hO H⟩⟩
  unfold yO; rw [Finset.sum_boole]
  have : (Finset.univ.filter fun k => j ∈ CO P O k).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      CO_unique P hI (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  exact_mod_cast this

end L41
end CoordBoundaries.Throughput


open Classical

namespace CoordBoundaries.Throughput
namespace L41

theorem lemma_4_1' {I : Instance} (hI : I.Valid) (P : Partition I.T) (K Δ q : ℕ) (hq : 100 ≤ q) :
    (∀ y : ℕ → Marg I P,
      P.IsRun K Δ q y (⌊(4 * I.n : ℝ) / (eta q * gammaP q)⌋₊ + 1) →
      ∃ i < ⌊(4 * I.n : ℝ) / (eta q * gammaP q)⌋₊ + 1,
        P.sqDist (y i) (y (i + 1)) ≤ gammaP q * P.margF (y (i + 1))) ∧
    (∀ O : Sched I, P.Certifies q Δ K O →
      (∀ Hs, (P.StageSet K Δ q Hs).Nonempty) ∧
      ∀ (y : ℕ → Marg I P) (M : ℕ), P.IsRun K Δ q y M → ∀ i ≤ M,
        (1 - 3 * eta q) * (OPT I : ℝ) ≤ P.margF (y i)) := by
  have hmem : ∀ (y : ℕ → Marg I P) (i : ℕ) (H : Fin P.len → Finset (Fin I.n)),
      H ∈ (List.range i).map (fun k => P.tracked (y k)) →
      H ∈ (List.range (i + 1)).map (fun k => P.tracked (y k)) := by
    intro y i H h
    simp only [List.mem_map, List.mem_range] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h; exact ⟨a, by omega, rfl⟩
  refine ⟨fun y hrun => ?_, fun O hO => ⟨fun Hs => ⟨_, yO_mem P hI q Δ K O hO Hs⟩, ?_⟩⟩
  · exact stop_abstract P q hq
      (fun i => P.StageSet K Δ q ((List.range i).map fun k => P.tracked (y k)))
      (fun i => stage_mono P K Δ q _ _ (hmem y i))
      (fun i a b ha hb => stage_mid P K Δ q _ a b ha hb)
      (fun i y' hy => stage_01 P K Δ q _ y' hy)
      (fun i y' hy => stage_Fn P K Δ q _ y' hy)
      (fun i y' hy => stage_F1 P K Δ q hq _ y' hy)
      y hrun
  · intro y M hrun i hi
    have hF := margF_yO P hI q Δ K O hO
    have hc : (1 - 2 * eta q) * (OPT I : ℝ) ≤ P.margF (yO P O) := by rw [hF]; exact hO.2.2.1
    have h := lower_abstract P q hq
      (fun i => P.StageSet K Δ q ((List.range i).map fun k => P.tracked (y k)))
      (yO P O) (fun i => yO_mem P hI q Δ K O hO _) (yO_01 P O) _ hc y M hrun i hi
    have he := eta_pos q hq
    have hOPT : (0 : ℝ) ≤ OPT I := Nat.cast_nonneg _
    nlinarith [mul_nonneg (mul_nonneg he.le he.le) hOPT]

end L41
end CoordBoundaries.Throughput

open CoordBoundaries.Throughput in
theorem solution {I : Instance} (hI : I.Valid) (P : Partition I.T) (K Δ q : ℕ) (hq : 100 ≤ q) :
    (∀ y : ℕ → Marg I P,
      P.IsRun K Δ q y (⌊(4 * I.n : ℝ) / (eta q * gammaP q)⌋₊ + 1) →
      ∃ i < ⌊(4 * I.n : ℝ) / (eta q * gammaP q)⌋₊ + 1,
        P.sqDist (y i) (y (i + 1)) ≤ gammaP q * P.margF (y (i + 1))) ∧
    (∀ O : Sched I, P.Certifies q Δ K O →
      (∀ Hs, (P.StageSet K Δ q Hs).Nonempty) ∧
      ∀ (y : ℕ → Marg I P) (M : ℕ), P.IsRun K Δ q y M → ∀ i ≤ M,
        (1 - 3 * eta q) * (OPT I : ℝ) ≤ P.margF (y i)) :=
  L41.lemma_4_1' hI P K Δ q hq
