-- Prove2me | solution 1 for BlottoFPTAS.Main.comparison_inequality
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:48:29.019863+00:00
-- url     : https://prove2.me/submissions/ab741c72-e67b-4a67-b54d-ddf8ebfaceb1

import Mathlib
import Definitions.hex_24.hex_64.Def_BlottoFPTAS_Main_Learning

open BlottoFPTAS.Main

namespace CI

noncomputable def kk {N : ℕ} (a a' : Fin N) : ℝ := if a < a' then 1 else if a = a' then 1 / 2 else 0

lemma kk_eq {N : ℕ} (a a' : Fin N) :
    kk a a' = (1/2) * (if a ≤ a' then 1 else 0) + (1/2) * (if a < a' then 1 else 0) := by
  unfold kk
  rcases lt_trichotomy a a' with h | h | h
  · simp [h, h.le]; norm_num
  · subst h; simp
  · simp [not_lt.mpr h.le, not_le.mpr h, h.ne']

lemma kk_symm {N : ℕ} (a a' : Fin N) : kk a a' = 1 - kk a' a := by
  unfold kk
  rcases lt_trichotomy a a' with h | h | h
  · simp [h, not_lt.mpr h.le, h.ne']
  · subst h; norm_num
  · simp [not_lt.mpr h.le, h, h.ne']

lemma inner_eq {N : ℕ} (d : Fin N → ℝ) (a' : Fin N) :
    ∑ a, d a * kk a a' = (1/2) * ∑ a ∈ Finset.univ.filter (· ≤ a'), d a +
      (1/2) * ∑ a ∈ Finset.univ.filter (· < a'), d a := by
  simp only [kk_eq, mul_add, Finset.sum_add_distrib, Finset.sum_filter, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_ <;> split_ifs <;> ring

lemma lt_bound {N : ℕ} (d : Fin N → ℝ) (M : ℝ)
    (hM : ∀ b, |∑ a ∈ Finset.univ.filter (· ≤ b), d a| ≤ M) (b : Fin N) :
    |∑ a ∈ Finset.univ.filter (· < b), d a| ≤ M := by
  by_cases hb : b.val = 0
  · have : Finset.univ.filter (· < b) = (∅ : Finset (Fin N)) := by
      ext a; simp [Fin.lt_def, hb]
    rw [this]; simpa using (abs_nonneg _).trans (hM b)
  · have hc : b.val - 1 < N := by omega
    have : Finset.univ.filter (· < b) = Finset.univ.filter (· ≤ (⟨b.val - 1, hc⟩ : Fin N)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [Fin.lt_iff_val_lt_val, Fin.le_iff_val_le_val]; simp only; omega
    rw [this]; exact hM _

lemma inner_bound {N : ℕ} (d : Fin N → ℝ) (M : ℝ)
    (hM : ∀ b, |∑ a ∈ Finset.univ.filter (· ≤ b), d a| ≤ M) (a' : Fin N) :
    |∑ a, d a * kk a a'| ≤ M := by
  rw [inner_eq]
  have h1 := hM a'
  have h2 := lt_bound d M hM a'
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]


variable {m N T : ℕ}

lemma cdfAux_margOf (π : (Fin m → Fin N) → ℝ) : cdfAux (margOf π) = cdfDistr π := by
  funext j a
  simp only [cdfAux, margOf, cdfDistr, cdfAlloc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_ite_eq]
  simp

lemma pair_sub (w : Fin m → ℝ) (l : Fin m → Bool × Fin N → ℝ) (F G : Fin m → Fin N → ℝ) :
    pair w l (fun j a => F j a - G j a) = pair w l F - pair w l G := by
  simp only [pair, ← Finset.sum_sub_distrib, ← mul_sub]

lemma pair_avg (w : Fin m → ℝ) (l : Fin m → Bool × Fin N → ℝ) (F : Fin T → Fin m → Fin N → ℝ) :
    pair w l (fun j a => (∑ t, F t j a) / T) = (∑ t, pair w l (F t)) / T := by
  simp only [pair]
  conv_rhs => rw [Finset.sum_div]; simp only [Finset.sum_div]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun sa _ => ?_
  ring

lemma pair_distr (w : Fin m → ℝ) (l : Fin m → Bool × Fin N → ℝ) (π : (Fin m → Fin N) → ℝ) :
    pair w l (cdfDistr π) = ∑ x, π x * pair w l (cdfAlloc x) := by
  simp only [pair, cdfDistr]
  conv_rhs => simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun sa _ => ?_
  ring

lemma cdfAux_avg (p : Fin T → Fin m → Fin N → ℝ) :
    cdfAux (avgAux p) = fun j a => (∑ t, cdfAux (p t) j a) / T := by
  funext j a
  simp only [cdfAux, avgAux, Finset.sum_div]
  rw [Finset.sum_comm]

lemma cdfDistr_list (xs : Fin T → Fin m → Fin N) :
    cdfDistr (listDist xs) = fun j a => (∑ t, cdfAlloc (xs t) j a) / T := by
  funext j a
  simp only [cdfDistr, listDist]
  rw [← Finset.sum_fiberwise Finset.univ xs (fun t => cdfAlloc (xs t) j a), Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => cdfAlloc x j a)]
  · simp; ring
  · intro t ht; simp at ht; rw [ht]

lemma fPay_avg_left (w : Fin m → ℝ) (p : Fin T → Fin m → Fin N → ℝ) (q : Fin m → Fin N → ℝ) :
    fPay w (avgAux p) q = (∑ t, fPay w (p t) q) / T := by
  simp only [fPay, avgAux]
  conv_rhs => rw [Finset.sum_div]; simp only [Finset.sum_div]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

lemma fPay_avg_right (w : Fin m → ℝ) (p : Fin m → Fin N → ℝ) (q : Fin T → Fin m → Fin N → ℝ) :
    fPay w p (avgAux q) = (∑ t, fPay w p (q t)) / T := by
  simp only [fPay, avgAux]
  conv_rhs => rw [Finset.sum_div]; simp only [Finset.sum_div]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  ring


lemma fPay_form (w : Fin m → ℝ) (r s : Fin m → Fin N → ℝ) :
    fPay w r s = ∑ j, w j * ∑ a', s j a' * ∑ a, r j a * kk a a' := by
  unfold fPay kk
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma fPay_form' (w : Fin m → ℝ) (r s : Fin m → Fin N → ℝ) :
    fPay w r s = ∑ j, w j * ∑ a, r j a * ∑ a', s j a' * kk a a' := by
  unfold fPay kk
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun a' _ => ?_
  ring

lemma le_sup (G : Fin N → ℝ) (b : Fin N) : |G b| ≤ ⨆ a, |G a| :=
  le_ciSup (f := fun a => |G a|) (Set.finite_range _).bddAbove b

lemma cdf_diff (r p : Fin m → Fin N → ℝ) (j : Fin m) (b : Fin N) :
    ∑ a ∈ Finset.univ.filter (· ≤ b), (r j a - p j a) = cdfAux r j b - cdfAux p j b := by
  simp [cdfAux, Finset.sum_sub_distrib]

lemma left_diff (w : Fin m → ℝ) (hw : ∀ j, 0 < w j) (r p s : Fin m → Fin N → ℝ)
    (hs : IsAux s) : fPay w r s - fPay w p s ≤ dW w (cdfAux p) (cdfAux r) := by
  rw [fPay_form, fPay_form, dW, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hw j).le
  rw [← Finset.sum_sub_distrib]
  set M := ⨆ a, |cdfAux p j a - cdfAux r j a|
  have hb : ∀ a', |∑ a, (r j a - p j a) * kk a a'| ≤ M := by
    intro a'
    apply inner_bound
    intro b
    rw [cdf_diff, abs_sub_comm]
    exact le_sup (fun a => cdfAux p j a - cdfAux r j a) b
  calc ∑ a', (s j a' * ∑ a, r j a * kk a a' - s j a' * ∑ a, p j a * kk a a')
      = ∑ a', s j a' * ∑ a, (r j a - p j a) * kk a a' := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun a _ => ?_; ring
    _ ≤ ∑ a', s j a' * M := by
        refine Finset.sum_le_sum fun a' _ => ?_
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb a')) ((hs j).1 a')
    _ = M := by rw [← Finset.sum_mul, (hs j).2, one_mul]

lemma right_diff (w : Fin m → ℝ) (hw : ∀ j, 0 < w j) (π q y : Fin m → Fin N → ℝ)
    (hπ : IsAux π) (hqy : ∀ j, ∑ a, q j a = ∑ a, y j a) :
    fPay w π q - fPay w π y ≤ dW w (cdfAux q) (cdfAux y) := by
  rw [fPay_form', fPay_form', dW, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hw j).le
  rw [← Finset.sum_sub_distrib]
  set M := ⨆ a, |cdfAux q j a - cdfAux y j a|
  have hb : ∀ a, |∑ a', (q j a' - y j a') * kk a' a| ≤ M := by
    intro a
    apply inner_bound
    intro b
    rw [cdf_diff]
    exact le_sup (fun a => cdfAux q j a - cdfAux y j a) b
  have he : ∀ a, ∑ a', (q j a' - y j a') * kk a a' = - ∑ a', (q j a' - y j a') * kk a' a := by
    intro a
    simp only [kk_symm a, mul_sub, mul_one, Finset.sum_sub_distrib, hqy j, sub_self]
    ring
  calc ∑ a, (π j a * ∑ a', q j a' * kk a a' - π j a * ∑ a', y j a' * kk a a')
      = ∑ a, π j a * ∑ a', (q j a' - y j a') * kk a a' := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun a' _ => ?_; ring
    _ ≤ ∑ a, π j a * M := by
        refine Finset.sum_le_sum fun a _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ ((hπ j).1 a)
        rw [he]
        exact (neg_le_abs _).trans (hb a)
    _ = M := by rw [← Finset.sum_mul, (hπ j).2, one_mul]

lemma margOf_aux {π : (Fin m → Fin N) → ℝ} (hπ : IsDist π) : IsAux (margOf π) := by
  intro j
  refine ⟨fun a => Finset.sum_nonneg fun x _ => mul_nonneg (hπ.1 x) (by split_ifs <;> norm_num), ?_⟩
  simp only [margOf]
  rw [Finset.sum_comm]
  simp [hπ.2]

lemma listDist_dist (hT : 0 < T) (xs : Fin T → Fin m → Fin N) : IsDist (listDist xs) := by
  refine ⟨fun x => by unfold listDist; positivity, ?_⟩
  simp only [listDist, ← Finset.sum_div]
  have : ∑ x, ((Finset.univ.filter fun t => xs t = x).card : ℝ) = T := by
    have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := xs)
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this.symm
  rw [this]; field_simp

lemma avgAux_sum (hT : 0 < T) (p : Fin T → Fin m → Fin N → ℝ) (hp : ∀ t, IsAux (p t)) (j : Fin m) :
    ∑ a, avgAux p j a = 1 := by
  simp only [avgAux, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp [fun t => (hp t j).2]
  omega

lemma exists_mult (hN : 0 < N) (w : Fin m → ℝ) (F G : Fin m → Fin N → ℝ) :
    ∃ l : Fin m → Bool × Fin N → ℝ, IsMult l ∧ pair w l (fun j a => F j a - G j a) = dW w F G := by
  have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  choose a h using fun j => Finite.exists_max (fun a : Fin N => |F j a - G j a|)
  let s : Fin m → Bool := fun j => decide (0 ≤ F j (a j) - G j (a j))
  refine ⟨fun j sa => if sa = (s j, a j) then 1 else 0, fun j => ⟨fun sa => by dsimp only; split_ifs <;> norm_num, ?_⟩, ?_⟩
  · simp
  · unfold pair dW
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hsup : (⨆ b, |F j b - G j b|) = |F j (a j) - G j (a j)| :=
      le_antisymm (ciSup_le (h j)) (le_sup (fun b => F j b - G j b) (a j))
    rw [hsup]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [s, sgn]
    split_ifs with hh
    · simp at hh; rw [abs_of_nonneg (sub_nonneg.mpr hh)]; ring
    · simp at hh; rw [abs_of_neg (sub_neg.mpr hh)]; ring

end CI

open CI

theorem solution {m N T : ℕ} (hN : 0 < N) (hT : 0 < T) (w : Fin m → ℝ)
    (hw : ∀ j, 0 < w j) (hsum : ∑ j, w j = 1)
    (Xs Ys : Finset (Fin m → Fin N))
    (p q : Fin T → Fin m → Fin N → ℝ) (lam mu : Fin T → Fin m → Bool × Fin N → ℝ)
    (xs ys : Fin T → Fin m → Fin N)
    (hp : ∀ t, IsAux (p t)) (hq : ∀ t, IsAux (q t))
    (hlam : ∀ t, IsMult (lam t)) (hmu : ∀ t, IsMult (mu t))
    (hxs : ∀ t, xs t ∈ Xs) (hys : ∀ t, ys t ∈ Ys)
    (R βopt : ℝ) (hR : 0 ≤ R) (hβ : 0 ≤ βopt)
    (hPart1 : ∀ (p' q' : Fin m → Fin N → ℝ) (lam' mu' : Fin m → Bool × Fin N → ℝ),
      IsAux p' → IsAux q' → IsMult lam' → IsMult mu' →
      (∑ t, ((fPay w (p t) (q t) + pair w (lam t) (cdfAux (p t))) -
          (fPay w p' (q t) + pair w (lam t) (cdfAux p')))) / T +
      (∑ t, ((fPay w (p t) q' - pair w (mu t) (cdfAux q')) -
          (fPay w (p t) (q t) - pair w (mu t) (cdfAux (q t))))) / T +
      (∑ t, (pair w lam' (fun j a => cdfAux (p t) j a - cdfAlloc (xs t) j a) -
          pair w (lam t) (fun j a => cdfAux (p t) j a - cdfAlloc (xs t) j a))) / T +
      (∑ t, (pair w mu' (fun j a => cdfAux (q t) j a - cdfAlloc (ys t) j a) -
          pair w (mu t) (fun j a => cdfAux (q t) j a - cdfAlloc (ys t) j a))) / T ≤ R)
    (hPart2x : ∀ t, ∀ x ∈ Xs, pair w (lam t) (cdfAlloc x) ≤ pair w (lam t) (cdfAlloc (xs t)) + βopt)
    (hPart2y : ∀ t, ∀ y ∈ Ys, pair w (mu t) (cdfAlloc y) ≤ pair w (mu t) (cdfAlloc (ys t)) + βopt) :
    ∀ π σ : (Fin m → Fin N) → ℝ, IsDist π → (∀ x, x ∉ Xs → π x = 0) →
      IsDist σ → (∀ y, y ∉ Ys → σ y = 0) →
      fPay w (margOf (listDist xs)) (margOf σ) - fPay w (margOf π) (margOf (listDist ys)) ≤
          fPay w (avgAux p) (margOf σ) - fPay w (margOf π) (avgAux q) +
            dW w (cdfAux (avgAux p)) (cdfDistr (listDist xs)) +
            dW w (cdfAux (avgAux q)) (cdfDistr (listDist ys)) ∧
        fPay w (avgAux p) (margOf σ) - fPay w (margOf π) (avgAux q) +
            dW w (cdfAux (avgAux p)) (cdfDistr (listDist xs)) +
            dW w (cdfAux (avgAux q)) (cdfDistr (listDist ys)) ≤ R + 2 * βopt := by
  intro π σ hπ hπX hσ hσY
  have hπ' := margOf_aux hπ
  have hσ' := margOf_aux hσ
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  constructor
  · have h1 := left_diff w hw (margOf (listDist xs)) (avgAux p) (margOf σ) hσ'
    have h2 := right_diff w hw (margOf π) (avgAux q) (margOf (listDist ys)) hπ'
      (fun j => by rw [avgAux_sum hT q hq j, ((margOf_aux (listDist_dist hT ys)) j).2])
    rw [cdfAux_margOf] at h1 h2
    linarith
  · obtain ⟨l', hl', hl'e⟩ := exists_mult hN w (cdfAux (avgAux p)) (cdfDistr (listDist xs))
    obtain ⟨u', hu', hu'e⟩ := exists_mult hN w (cdfAux (avgAux q)) (cdfDistr (listDist ys))
    have H := hPart1 (margOf π) (margOf σ) l' u' hπ' hσ' hl' hu'
    simp only [pair_sub] at H
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_div, sub_div] at H
    rw [pair_sub] at hl'e hu'e
    have E1 := fPay_avg_left w p (margOf σ)
    have E2 := fPay_avg_right w (margOf π) q
    have E3 := pair_avg w l' (fun t => cdfAux (p t))
    have E4 := pair_avg w l' (fun t => cdfAlloc (xs t))
    have E5 := pair_avg w u' (fun t => cdfAux (q t))
    have E6 := pair_avg w u' (fun t => cdfAlloc (ys t))
    rw [← cdfAux_avg] at E3 E5
    rw [← cdfDistr_list] at E4 E6
    have I1 : ∀ t, pair w (lam t) (cdfAux (margOf π)) ≤ pair w (lam t) (cdfAlloc (xs t)) + βopt := by
      intro t
      rw [cdfAux_margOf, pair_distr]
      calc ∑ x, π x * pair w (lam t) (cdfAlloc x)
          ≤ ∑ x, π x * (pair w (lam t) (cdfAlloc (xs t)) + βopt) := by
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hx : x ∈ Xs
            · exact mul_le_mul_of_nonneg_left (hPart2x t x hx) (hπ.1 x)
            · rw [hπX x hx]; simp
        _ = _ := by rw [← Finset.sum_mul, hπ.2, one_mul]
    have I2 : ∀ t, pair w (mu t) (cdfAux (margOf σ)) ≤ pair w (mu t) (cdfAlloc (ys t)) + βopt := by
      intro t
      rw [cdfAux_margOf, pair_distr]
      calc ∑ x, σ x * pair w (mu t) (cdfAlloc x)
          ≤ ∑ x, σ x * (pair w (mu t) (cdfAlloc (ys t)) + βopt) := by
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hx : x ∈ Ys
            · exact mul_le_mul_of_nonneg_left (hPart2y t x hx) (hσ.1 x)
            · rw [hσY x hx]; simp
        _ = _ := by rw [← Finset.sum_mul, hσ.2, one_mul]
    have J1 : (∑ t, pair w (lam t) (cdfAux (margOf π))) / T ≤
        (∑ t, pair w (lam t) (cdfAlloc (xs t))) / T + βopt := by
      have := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => I1 t
      rw [Finset.sum_add_distrib] at this
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      rw [div_add' _ _ _ hTr.ne', div_le_div_iff_of_pos_right hTr]; linarith
    have J2 : (∑ t, pair w (mu t) (cdfAux (margOf σ))) / T ≤
        (∑ t, pair w (mu t) (cdfAlloc (ys t))) / T + βopt := by
      have := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => I2 t
      rw [Finset.sum_add_distrib] at this
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      rw [div_add' _ _ _ hTr.ne', div_le_div_iff_of_pos_right hTr]; linarith
    linarith
