-- Prove2me | solution 1 for NearlyOptimalListLabeling.lemma10
-- status  : ACCEPTED   (prove)
-- author  : @rainrat
-- created : 2026-12-04T21:43:34.745531+00:00
-- url     : https://prove2.me/submissions/10dbaaf7-a27c-4d48-895a-50db31f3f816

import Definitions.hex_56.hex_22.Def_NearlyOptimalListLabeling_Windows
import Theorems.hex_19.hex_c3.Thm_NearlyOptimalListLabeling_proposition20
import Theorems.hex_f1.hex_8a.Thm_NearlyOptimalListLabeling_lemma19

open NearlyOptimalListLabeling
open NearlyOptimalListLabeling.WindowExperiment

namespace NearlyOptimalListLabeling.WindowExperiment

private lemma div_lt_windowCount_aux (n w v : ℕ) (hw : 0 < w) (hv : v < n) :
    v / w < (n + w - 1) / w := by
  rw [Nat.div_lt_iff_lt_mul hw]
  have hdecomp := Nat.div_add_mod (n + w - 1) w
  have hrem := Nat.mod_lt (n + w - 1) hw
  have hnw : n + w - 1 = n + (w - 1) := by omega
  rw [hnw] at hdecomp hrem ⊢
  rw [mul_comm w] at hdecomp
  omega

private lemma mul_add_div_self (j t w : ℕ) (hw : 0 < w) (ht : t < w) :
    (j * w + t) / w = j := by
  rw [mul_comm j w, Nat.mul_add_div hw, Nat.div_eq_of_lt ht, add_zero]

lemma width_pos (E : WindowExperiment) (hfit : E.Fits) (k : ℕ) : 0 < E.width k := by
  rcases hfit with ⟨hm, hb, hK, hn, hcap⟩
  change 0 < windowWidth E.base E.maxScale k
  unfold windowWidth
  exact Nat.mul_pos hb (Nat.pow_pos (by omega))

lemma div_lt_windowCount (E : WindowExperiment) (hfit : E.Fits) (k : ℕ)
    (v : Fin E.directions.length) : v.val / E.width k < E.windowCount k := by
  simpa [WindowExperiment.windowCount] using
    div_lt_windowCount_aux E.directions.length (E.width k) v.val (width_pos E hfit k) v.isLt

lemma window_get (E : WindowExperiment) (k j : ℕ) (t : Fin (E.window k j).length) :
    (E.window k j).get t =
      E.directions.get ⟨j * E.width k + t.val, by
        have ht : t.val < min (E.width k) (E.directions.length - j * E.width k) := by
          simpa [WindowExperiment.window, List.length_take, List.length_drop] using t.isLt
        omega⟩ := by
  have htmin : t.val < min (E.width k) (E.directions.length - j * E.width k) := by
    simpa [WindowExperiment.window, List.length_take, List.length_drop] using t.isLt
  have htdrop : t.val < (E.directions.drop (j * E.width k)).length := by
    simp [List.length_drop]
    omega
  have hidx : j * E.width k + t.val < E.directions.length := by omega
  calc
    (E.window k j).get t = (E.window k j)[t.val] := by rw [List.get_eq_getElem]
    _ = ((E.directions.drop (j * E.width k)).take (E.width k))[t.val] := by rfl
    _ = (E.directions.drop (j * E.width k))[t.val] := by rw [List.getElem_take]
    _ = E.directions[j * E.width k + t.val] := by rw [List.getElem_drop]
    _ = E.directions.get ⟨j * E.width k + t.val, hidx⟩ := by rw [List.get_eq_getElem]

lemma skewOf_eq_sum_sign_int (L : List Bool) :
    skewOf L = ∑ i : Fin L.length, sign (L.get i) := by
  calc
    skewOf L = skewOf (List.ofFn L.get) := by rw [List.ofFn_get]
    _ = (List.ofFn (fun i : Fin L.length => sign (L.get i))).sum := by simp [skewOf]
    _ = ∑ i : Fin L.length, sign (L.get i) := by rw [List.sum_ofFn]

lemma skewOf_eq_sum_sign (L : List Bool) :
    (skewOf L : ℝ) = ∑ i : Fin L.length, (sign (L.get i) : ℝ) := by
  exact_mod_cast skewOf_eq_sum_sign_int L

lemma insertionSkew_eq_fiber_sum (E : WindowExperiment) (hfit : E.Fits) (k : ℕ)
    (j : Fin (E.windowCount k)) :
    (E.insertionSkew k j.val : ℝ) =
      ∑ v ∈ (Finset.univ.filter fun v : Fin E.directions.length => v.val / E.width k = j.val),
        (sign (E.directions.get v) : ℝ) := by
  classical
  have hw : 0 < E.width k := width_pos E hfit k
  have hlen : (E.window k j.val).length =
      min (E.width k) (E.directions.length - j.val * E.width k) := by
    simp [WindowExperiment.window, List.length_take, List.length_drop]
  have hjw : j.val * E.width k < E.directions.length := by
    have h := (Nat.lt_div_iff_mul_lt hw).mp j.isLt
    have hsub : (E.directions.length + E.width k - 1) - (E.width k - 1) =
        E.directions.length := by omega
    simpa [WindowExperiment.windowCount, hsub] using h
  change (skewOf (E.window k j.val) : ℝ) = _
  rw [skewOf_eq_sum_sign]
  refine Finset.sum_bij (fun t _ => ⟨j.val * E.width k + t.val, by
      have ht : t.val < min (E.width k) (E.directions.length - j.val * E.width k) := by
        simpa [hlen] using t.isLt
      omega⟩) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply mul_add_div_self j.val t.val (E.width k) hw
    have ht : t.val < min (E.width k) (E.directions.length - j.val * E.width k) := by
      simpa [hlen] using t.isLt
    omega
  · intro t1 ht1 t2 ht2 heq
    apply Fin.ext
    have hv := congrArg Fin.val heq
    simp only at hv
    omega
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hdecomp := Nat.div_add_mod v.val (E.width k)
    have hv_eq : v.val = j.val * E.width k + v.val % E.width k := by
      rw [hv] at hdecomp
      nlinarith [hdecomp]
    have hmod : v.val % E.width k < E.width k := Nat.mod_lt _ hw
    have htlt : v.val % E.width k < (E.window k j.val).length := by
      rw [hlen]
      omega
    refine ⟨⟨v.val % E.width k, htlt⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    exact hv_eq.symm
  · intro t ht
    have hget := window_get E k j.val t
    have hget' : (E.window k j.val)[t.val] = E.directions[j.val * E.width k + t.val] := by
      simpa [List.get_eq_getElem] using hget
    simp [hget']

lemma sum_sign_weighted (E : WindowExperiment) (hfit : E.Fits) (k : ℕ) (h : ℕ → ℝ) :
    (∑ v : Fin E.directions.length,
        (sign (E.directions.get v) : ℝ) * h (v.val / E.width k)) =
      ∑ j : Fin (E.windowCount k), (E.insertionSkew k j.val : ℝ) * h j.val := by
  classical
  let g : Fin E.directions.length → Fin (E.windowCount k) :=
    fun v => ⟨v.val / E.width k, div_lt_windowCount E hfit k v⟩
  have hf := Finset.sum_fiberwise (Finset.univ : Finset (Fin E.directions.length)) g
    (fun v => (sign (E.directions.get v) : ℝ) * h (v.val / E.width k))
  calc
    (∑ v : Fin E.directions.length,
        (sign (E.directions.get v) : ℝ) * h (v.val / E.width k))
        = ∑ j : Fin (E.windowCount k),
            ∑ v ∈ (Finset.univ.filter fun v : Fin E.directions.length => g v = j),
              (sign (E.directions.get v) : ℝ) * h (v.val / E.width k) := by
          exact hf.symm
    _ = ∑ j : Fin (E.windowCount k), (E.insertionSkew k j.val : ℝ) * h j.val := by
      apply Finset.sum_congr rfl
      intro j hj
      have hfilter : (Finset.univ.filter fun v : Fin E.directions.length => g v = j) =
          (Finset.univ.filter fun v : Fin E.directions.length => v.val / E.width k = j.val) := by
        ext v
        simp [g, Fin.ext_iff]
      rw [hfilter]
      calc
        (∑ v ∈ (Finset.univ.filter fun v : Fin E.directions.length =>
            v.val / E.width k = j.val),
            (sign (E.directions.get v) : ℝ) * h (v.val / E.width k))
            = ∑ v ∈ (Finset.univ.filter fun v : Fin E.directions.length =>
                v.val / E.width k = j.val),
                h j.val * (sign (E.directions.get v) : ℝ) := by
              apply Finset.sum_congr rfl
              intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              rw [hv]
              ring
        _ = h j.val * (∑ v ∈ (Finset.univ.filter fun v : Fin E.directions.length =>
                v.val / E.width k = j.val), (sign (E.directions.get v) : ℝ)) := by
              rw [Finset.mul_sum]
        _ = (E.insertionSkew k j.val : ℝ) * h j.val := by
              rw [← insertionSkew_eq_fiber_sum E hfit k j]
              ring

lemma pairedSkews_eq_fin_sum (E : WindowExperiment) (k : ℕ) :
    E.pairedSkews k = ∑ j : Fin (E.windowCount k),
      if j.val % 2 = 1 then
        (E.insertionSkew k (j.val - 1) : ℝ) * E.insertionSkew k j.val
      else 0 := by
  rw [WindowExperiment.pairedSkews, Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Finset.mem_range.mp hj]

lemma sum_insertionSkew_arraySkew (E : WindowExperiment) (_hfit : E.Fits) (k : ℕ) :
    (∑ j : Fin (E.windowCount k),
        (E.insertionSkew k j.val : ℝ) * E.arraySkew k j.val) =
      (E.capacity : ℝ) / (E.beta * E.width k) * E.pairedSkews k := by
  rw [pairedSkews_eq_fin_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hodd : j.val % 2 = 1
  · simp [WindowExperiment.arraySkew, hodd]
    ring
  · simp [WindowExperiment.arraySkew, hodd]

lemma sum_normalizedDrift (E : WindowExperiment) (hfit : E.Fits) (k : ℕ)
    (hbeta_pos : 0 < E.beta) :
    (∑ v : Fin E.directions.length, E.normalizedDrift k v) =
      2 * (1 - E.finalFree) / (E.beta * E.width k) * E.pairedSkews k -
        (skewOf E.directions : ℝ) ^ 2 / (E.capacity : ℝ) := by
  classical
  have hcap : (E.capacity : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hfit.1)
  have hw : (E.width k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (width_pos E hfit k))
  have hbw : E.beta * (E.width k : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hbeta_pos) hw
  have hsign : (∑ v : Fin E.directions.length, (sign (E.directions.get v) : ℝ)) =
      (skewOf E.directions : ℝ) := by
    rw [← skewOf_eq_sum_sign]
  have harray :
      (∑ v : Fin E.directions.length,
        (sign (E.directions.get v) : ℝ) * E.arraySkew k (v.val / E.width k)) =
      (E.capacity : ℝ) / (E.beta * E.width k) * E.pairedSkews k := by
    rw [sum_sign_weighted E hfit k (fun j => E.arraySkew k j)]
    exact sum_insertionSkew_arraySkew E hfit k
  simp only [WindowExperiment.normalizedDrift, WindowExperiment.numerator]
  rw [← Finset.sum_div]
  have hnum :
      (∑ v : Fin E.directions.length,
        (sign (E.directions.get v) : ℝ) *
          (2 * (1 - E.finalFree) * E.arraySkew k (v.val / E.width k) -
            (skewOf E.directions : ℝ))) =
      2 * (1 - E.finalFree) * (E.capacity : ℝ) / (E.beta * E.width k) *
          E.pairedSkews k - (skewOf E.directions : ℝ) ^ 2 := by
    calc
      (∑ v : Fin E.directions.length,
        (sign (E.directions.get v) : ℝ) *
          (2 * (1 - E.finalFree) * E.arraySkew k (v.val / E.width k) -
            (skewOf E.directions : ℝ)))
          = ∑ v : Fin E.directions.length,
              ((2 * (1 - E.finalFree)) * ((sign (E.directions.get v) : ℝ) *
                  E.arraySkew k (v.val / E.width k)) -
                (skewOf E.directions : ℝ) * (sign (E.directions.get v) : ℝ)) := by
            apply Finset.sum_congr rfl
            intro v hv
            ring
      _ = 2 * (1 - E.finalFree) *
            (∑ v : Fin E.directions.length,
              (sign (E.directions.get v) : ℝ) * E.arraySkew k (v.val / E.width k)) -
            (skewOf E.directions : ℝ) *
              (∑ v : Fin E.directions.length, (sign (E.directions.get v) : ℝ)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * (1 - E.finalFree) * (E.capacity : ℝ) / (E.beta * E.width k) *
            E.pairedSkews k - (skewOf E.directions : ℝ) ^ 2 := by
            rw [harray, hsign]
            ring
  rw [hnum]
  field_simp [hcap]

lemma quota_pos (E : WindowExperiment) (hfit : E.Fits) : 0 < E.quota := by
  unfold WindowExperiment.quota
  exact width_pos E hfit 0

lemma width_mul_pow (E : WindowExperiment) (k : ℕ) (hk : k ≤ E.maxScale) :
    E.width k * 2 ^ k = E.quota := by
  change windowWidth E.base E.maxScale k * 2 ^ k =
    windowWidth E.base E.maxScale 0
  unfold windowWidth
  calc
    E.base * 2 ^ (E.maxScale - k) * 2 ^ k = E.base * (2 ^ (E.maxScale - k) * 2 ^ k) := by ring
    _ = E.base * 2 ^ ((E.maxScale - k) + k) := by rw [← pow_add]
    _ = E.base * 2 ^ E.maxScale := by rw [Nat.sub_add_cancel hk]
    _ = E.base * 2 ^ (E.maxScale - 0) := by rw [Nat.sub_zero]

lemma windowCount_zero (E : WindowExperiment) (hfit : E.Fits)
    (hne : 0 < E.directions.length) : E.windowCount 0 = 1 := by
  change (E.directions.length + E.quota - 1) / E.quota = 1
  apply Nat.div_eq_of_lt_le
  · have hq : 0 < E.quota := quota_pos E hfit
    omega
  · have hn : E.directions.length ≤ E.quota := hfit.2.2.2.1
    omega

lemma insertionSkew_zero_zero (E : WindowExperiment) (hfit : E.Fits)
    (_hne : 0 < E.directions.length) :
    E.insertionSkew 0 0 = skewOf E.directions := by
  have hq : E.directions.length ≤ E.quota := hfit.2.2.2.1
  change skewOf ((E.directions.drop (0 * E.width 0)).take (E.width 0)) = skewOf E.directions
  simp only [zero_mul, List.drop_zero]
  exact congrArg skewOf (List.take_of_length_le hq)

lemma pairedSkews_zero (E : WindowExperiment) (hfit : E.Fits)
    (hne : 0 < E.directions.length) : E.pairedSkews 0 = 0 := by
  rw [WindowExperiment.pairedSkews, windowCount_zero E hfit hne]
  simp

lemma squaredSkews_zero (E : WindowExperiment) (hfit : E.Fits)
    (hne : 0 < E.directions.length) :
    E.squaredSkews 0 = (skewOf E.directions : ℝ) ^ 2 := by
  rw [WindowExperiment.squaredSkews, windowCount_zero E hfit hne]
  simp [insertionSkew_zero_zero E hfit hne]

lemma sum_scaleMass (K : ℕ) : (∑ k : Fin (K + 1), scaleMass K k) = 1 := by
  rw [Fin.sum_univ_succ]
  simp [scaleMass]

lemma scaleMass_factor (E : WindowExperiment) (hfit : E.Fits) (hbeta_pos : 0 < E.beta)
    (k : Fin (E.maxScale + 1)) (hk0 : k.val ≠ 0) :
    scaleMass E.maxScale k *
        (2 * (1 - E.finalFree) / (E.beta * E.width k.val)) =
      (1 + (k.val : ℝ) / E.maxScale) * E.effectiveAlpha *
        (1 - E.finalFree) / ((E.capacity : ℝ) * E.beta) := by
  have hk_le : k.val ≤ E.maxScale := Nat.le_of_lt_succ k.isLt
  have hw_pos : 0 < E.width k.val := width_pos E hfit k.val
  have hq_pos : 0 < E.quota := quota_pos E hfit
  have hm_pos : 0 < E.capacity := hfit.1
  have hwq : (E.width k.val : ℝ) * (2 : ℝ) ^ k.val = (E.quota : ℝ) := by
    exact_mod_cast width_mul_pow E k.val hk_le
  have hpow : ((1 / 2 : ℝ) ^ (k.val + 1)) * (2 : ℝ) ^ (k.val + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  have hhalf : (1 / 2 : ℝ) ^ (k.val + 1) * (2 : ℝ) ^ k.val = 1 / 2 := by
    calc
      (1 / 2 : ℝ) ^ (k.val + 1) * (2 : ℝ) ^ k.val =
          ((1 / 2 : ℝ) ^ (k.val + 1) * (2 : ℝ) ^ (k.val + 1)) / 2 := by
        rw [pow_succ]
        field_simp
        ring
      _ = 1 / 2 := by rw [hpow]
  have hinv : (1 : ℝ) / (E.beta * E.width k.val) =
      (2 : ℝ) ^ k.val / (E.beta * E.quota) := by
    field_simp [ne_of_gt hw_pos, ne_of_gt hq_pos, ne_of_gt hbeta_pos]
    exact hwq.symm
  calc
    scaleMass E.maxScale k * (2 * (1 - E.finalFree) / (E.beta * E.width k.val))
        = ((1 / 2 : ℝ) ^ (k.val + 1) * (1 + (k.val : ℝ) / E.maxScale)) *
            (2 * (1 - E.finalFree) * (1 / (E.beta * E.width k.val))) := by
          simp [scaleMass, positiveScaleMass, hk0, div_eq_mul_inv]
    _ = ((1 / 2 : ℝ) ^ (k.val + 1) * (1 + (k.val : ℝ) / E.maxScale)) *
          (2 * (1 - E.finalFree) * ((2 : ℝ) ^ k.val / (E.beta * E.quota))) := by
          rw [hinv]
    _ = (1 + (k.val : ℝ) / E.maxScale) * (1 - E.finalFree) /
          ((E.quota : ℝ) * E.beta) := by
          calc
            ((1 / 2 : ℝ) ^ (k.val + 1) * (1 + (k.val : ℝ) / E.maxScale)) *
                (2 * (1 - E.finalFree) * ((2 : ℝ) ^ k.val / (E.beta * E.quota)))
                = ((1 + (k.val : ℝ) / E.maxScale) * (1 - E.finalFree) /
                    ((E.quota : ℝ) * E.beta)) *
                    (2 * ((1 / 2 : ℝ) ^ (k.val + 1) * (2 : ℝ) ^ k.val)) := by
                  ring
            _ = (1 + (k.val : ℝ) / E.maxScale) * (1 - E.finalFree) /
                  ((E.quota : ℝ) * E.beta) := by
                  rw [hhalf]
                  ring
    _ = (1 + (k.val : ℝ) / E.maxScale) * E.effectiveAlpha *
          (1 - E.finalFree) / ((E.capacity : ℝ) * E.beta) := by
          simp [WindowExperiment.effectiveAlpha]
          field_simp [ne_of_gt hm_pos, ne_of_gt hq_pos]

lemma sum_arraySkew_sq_fin_le (E : WindowExperiment) (k : ℕ) :
    (∑ j : Fin (E.windowCount k), (E.arraySkew k j.val) ^ 2) ≤
      ((E.capacity : ℝ) / (E.beta * E.width k)) ^ 2 * E.squaredSkews k := by
  classical
  let c : ℝ := (E.capacity : ℝ) / (E.beta * E.width k)
  let wc := E.windowCount k
  let oddSet : Finset ℕ := (Finset.range wc).filter (fun j => j % 2 = 1)
  have hsum1 : (∑ j : Fin wc, (E.arraySkew k j.val) ^ 2) =
      ∑ j ∈ oddSet, c ^ 2 * (E.insertionSkew k (j - 1) : ℝ) ^ 2 := by
    rw [Finset.sum_fin_eq_sum_range]
    simp only [oddSet, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    by_cases hodd : j % 2 = 1
    · simp [WindowExperiment.arraySkew, hodd, hj, c]
      ring
    · simp [WindowExperiment.arraySkew, hodd, hj]
  have hinj : Set.InjOn (fun j : ℕ => j - 1) (↑oddSet : Set ℕ) := by
    intro a ha b hb heq
    simp only [oddSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    change a - 1 = b - 1 at heq
    have hapos : 0 < a := by omega
    have hbpos : 0 < b := by omega
    omega
  have himage : oddSet.image (fun j => j - 1) ⊆ Finset.range wc := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    simp only [oddSet, Finset.mem_filter, Finset.mem_range] at hj
    simp only [Finset.mem_range]
    omega
  calc
    (∑ j : Fin (E.windowCount k), (E.arraySkew k j.val) ^ 2)
        = ∑ j ∈ oddSet, c ^ 2 * (E.insertionSkew k (j - 1) : ℝ) ^ 2 := by
          simpa [wc] using hsum1
    _ = ∑ i ∈ oddSet.image (fun j => j - 1), c ^ 2 * (E.insertionSkew k i : ℝ) ^ 2 := by
          rw [Finset.sum_image hinj]
    _ ≤ ∑ i ∈ Finset.range wc, c ^ 2 * (E.insertionSkew k i : ℝ) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg himage
          intro i hi hnot
          positivity
    _ = c ^ 2 * E.squaredSkews k := by
          simp [wc, WindowExperiment.squaredSkews, Finset.mul_sum]
    _ = ((E.capacity : ℝ) / (E.beta * E.width k)) ^ 2 * E.squaredSkews k := by
          rfl

lemma fiber_card_eq_window_length (E : WindowExperiment) (hfit : E.Fits) (k : ℕ)
    (j : Fin (E.windowCount k)) :
    (Finset.univ.filter fun v : Fin E.directions.length => v.val / E.width k = j.val).card =
      (E.window k j.val).length := by
  classical
  have hw : 0 < E.width k := width_pos E hfit k
  have hlen : (E.window k j.val).length =
      min (E.width k) (E.directions.length - j.val * E.width k) := by
    simp [WindowExperiment.window, List.length_take, List.length_drop]
  have hjw : j.val * E.width k < E.directions.length := by
    have h := (Nat.lt_div_iff_mul_lt hw).mp j.isLt
    have hsub : (E.directions.length + E.width k - 1) - (E.width k - 1) =
        E.directions.length := by omega
    simpa [WindowExperiment.windowCount, hsub] using h
  have hcard := Finset.card_bij
    (s := (Finset.univ : Finset (Fin (E.window k j.val).length)))
    (t := (Finset.univ.filter fun v : Fin E.directions.length => v.val / E.width k = j.val))
    (fun t _ => ⟨j.val * E.width k + t.val, by
      have ht : t.val < min (E.width k) (E.directions.length - j.val * E.width k) := by
        simpa [hlen] using t.isLt
      omega⟩)
    (by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply mul_add_div_self j.val t.val (E.width k) hw
      have ht : t.val < min (E.width k) (E.directions.length - j.val * E.width k) := by
        simpa [hlen] using t.isLt
      omega)
    (by
      intro t1 ht1 t2 ht2 heq
      apply Fin.ext
      have hv := congrArg Fin.val heq
      simp only at hv
      omega)
    (by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hdecomp := Nat.div_add_mod v.val (E.width k)
      have hv_eq : v.val = j.val * E.width k + v.val % E.width k := by
        rw [hv] at hdecomp
        nlinarith [hdecomp]
      have hmod : v.val % E.width k < E.width k := Nat.mod_lt _ hw
      have htlt : v.val % E.width k < (E.window k j.val).length := by
        rw [hlen]
        omega
      refine ⟨⟨v.val % E.width k, htlt⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      exact hv_eq.symm)
  simpa using hcard.symm

lemma fiber_card_le_width (E : WindowExperiment) (hfit : E.Fits) (k : ℕ)
    (j : Fin (E.windowCount k)) :
    (Finset.univ.filter fun v : Fin E.directions.length => v.val / E.width k = j.val).card ≤
      E.width k := by
  rw [fiber_card_eq_window_length E hfit k j]
  simp [WindowExperiment.window, List.length_take]

lemma sum_arraySkew_sq_le (E : WindowExperiment) (hfit : E.Fits) (k : ℕ) :
    (∑ v : Fin E.directions.length, (E.arraySkew k (v.val / E.width k)) ^ 2) ≤
      (E.capacity : ℝ) ^ 2 / (E.beta ^ 2 * E.width k) * E.squaredSkews k := by
  classical
  let g : Fin E.directions.length → Fin (E.windowCount k) :=
    fun v => ⟨v.val / E.width k, div_lt_windowCount E hfit k v⟩
  have hf := Finset.sum_fiberwise (Finset.univ : Finset (Fin E.directions.length)) g
    (fun v => (E.arraySkew k (v.val / E.width k)) ^ 2)
  calc
    (∑ v : Fin E.directions.length, (E.arraySkew k (v.val / E.width k)) ^ 2)
        = ∑ j : Fin (E.windowCount k),
            ∑ v ∈ (Finset.univ.filter fun v : Fin E.directions.length => g v = j),
              (E.arraySkew k (v.val / E.width k)) ^ 2 := by
          exact hf.symm
    _ ≤ ∑ j : Fin (E.windowCount k),
          (E.width k : ℝ) * (E.arraySkew k j.val) ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          have hfilter : (Finset.univ.filter fun v : Fin E.directions.length => g v = j) =
              (Finset.univ.filter fun v : Fin E.directions.length =>
                v.val / E.width k = j.val) := by
            ext v
            simp [g, Fin.ext_iff]
          rw [hfilter]
          calc
            (∑ v ∈ (Finset.univ.filter fun v : Fin E.directions.length =>
                v.val / E.width k = j.val),
                (E.arraySkew k (v.val / E.width k)) ^ 2)
                = ∑ v ∈ (Finset.univ.filter fun v : Fin E.directions.length =>
                    v.val / E.width k = j.val), (E.arraySkew k j.val) ^ 2 := by
                  apply Finset.sum_congr rfl
                  intro v hv
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
                  rw [hv]
            _ = ((Finset.univ.filter fun v : Fin E.directions.length =>
                    v.val / E.width k = j.val).card : ℝ) * (E.arraySkew k j.val) ^ 2 := by
                  simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (E.width k : ℝ) * (E.arraySkew k j.val) ^ 2 := by
                  gcongr
                  exact_mod_cast fiber_card_le_width E hfit k j
    _ = (E.width k : ℝ) *
          (∑ j : Fin (E.windowCount k), (E.arraySkew k j.val) ^ 2) := by
          rw [Finset.mul_sum]
    _ ≤ (E.width k : ℝ) *
          (((E.capacity : ℝ) / (E.beta * E.width k)) ^ 2 * E.squaredSkews k) := by
          gcongr
          exact sum_arraySkew_sq_fin_le E k
    _ = (E.capacity : ℝ) ^ 2 / (E.beta ^ 2 * E.width k) * E.squaredSkews k := by
          have hw : (E.width k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (width_pos E hfit k))
          field_simp [hw]

lemma one_sub_finalFree_eq (E : WindowExperiment) :
    1 - E.finalFree = (E.initialCount + E.directions.length : ℕ) / (E.capacity : ℝ) := by
  simp [WindowExperiment.finalFree]

lemma one_sub_finalFree_nonneg (E : WindowExperiment) (_hfit : E.Fits) :
    0 ≤ 1 - E.finalFree := by
  rw [one_sub_finalFree_eq]
  positivity

lemma one_sub_finalFree_le_one (E : WindowExperiment) (hfit : E.Fits) :
    1 - E.finalFree ≤ 1 := by
  rw [one_sub_finalFree_eq]
  apply (div_le_one (by exact_mod_cast hfit.1)).mpr
  exact_mod_cast hfit.2.2.2.2

lemma abs_sign (b : Bool) : |(sign b : ℝ)| = 1 := by
  cases b <;> simp [sign]

lemma sign_sq (b : Bool) : (sign b : ℝ) ^ 2 = 1 := by
  cases b <;> simp [sign]

lemma abs_insertionSkew_le_width (E : WindowExperiment) (_hfit : E.Fits) (k j : ℕ) :
    |(E.insertionSkew k j : ℝ)| ≤ (E.width k : ℝ) := by
  rw [WindowExperiment.insertionSkew, skewOf_eq_sum_sign]
  calc
    |∑ t : Fin (E.window k j).length, (sign ((E.window k j).get t) : ℝ)|
        ≤ ∑ t : Fin (E.window k j).length, |(sign ((E.window k j).get t) : ℝ)| := by
          exact Finset.abs_sum_le_sum_abs _ _
    _ = (E.window k j).length := by simp [abs_sign]
    _ ≤ (E.width k : ℝ) := by
          simp [WindowExperiment.window, List.length_take]

lemma arraySkew_abs_le (E : WindowExperiment) (hfit : E.Fits) (hbeta_pos : 0 < E.beta)
    (k j : ℕ) : |E.arraySkew k j| ≤ (E.capacity : ℝ) / E.beta := by
  by_cases hodd : j % 2 = 1
  · rw [WindowExperiment.arraySkew, if_pos hodd]
    rw [abs_div, abs_mul, abs_of_pos (show 0 < (E.capacity : ℝ) by exact_mod_cast hfit.1)]
    rw [abs_mul, abs_of_pos hbeta_pos, abs_of_pos (show 0 < (E.width k : ℝ) by exact_mod_cast (width_pos E hfit k))]
    have hle := abs_insertionSkew_le_width E hfit k (j - 1)
    have hwpos : 0 < (E.width k : ℝ) := by exact_mod_cast (width_pos E hfit k)
    field_simp [ne_of_gt hbeta_pos, ne_of_gt hwpos]
    nlinarith [hle]
  · simp [WindowExperiment.arraySkew, hodd]
    positivity

lemma normalizedDrift_sq_le (E : WindowExperiment) (hfit : E.Fits) (k : ℕ)
    (v : Fin E.directions.length) :
    E.normalizedDrift k v ^ 2 ≤
      (8 * (E.arraySkew k (v.val / E.width k)) ^ 2 +
        2 * (skewOf E.directions : ℝ) ^ 2) / (E.capacity : ℝ) ^ 2 := by
  classical
  let Q : ℝ := E.arraySkew k (v.val / E.width k)
  let D : ℝ := (skewOf E.directions : ℝ)
  let m : ℝ := E.capacity
  have hFF0 : 0 ≤ 1 - E.finalFree := one_sub_finalFree_nonneg E hfit
  have hFF1 : 1 - E.finalFree ≤ 1 := one_sub_finalFree_le_one E hfit
  have hFFsq : (1 - E.finalFree) ^ 2 ≤ 1 := by nlinarith
  have hquad : (2 * (1 - E.finalFree) * Q - D) ^ 2 ≤
      2 * (2 * (1 - E.finalFree) * Q) ^ 2 + 2 * D ^ 2 := by
    nlinarith [sq_nonneg (2 * (1 - E.finalFree) * Q + D)]
  have hcoef : (1 - E.finalFree) ^ 2 * Q ^ 2 ≤ Q ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right hFFsq (sq_nonneg Q)
  have ha : (2 * (1 - E.finalFree) * Q) ^ 2 ≤ 4 * Q ^ 2 := by
    nlinarith
  have hX : (2 * (1 - E.finalFree) * Q - D) ^ 2 ≤ 8 * Q ^ 2 + 2 * D ^ 2 := by
    nlinarith
  have hdiv : (2 * (1 - E.finalFree) * Q - D) ^ 2 / m ^ 2 ≤
      (8 * Q ^ 2 + 2 * D ^ 2) / m ^ 2 := by
    exact div_le_div_of_nonneg_right hX (sq_nonneg m)
  simpa [WindowExperiment.normalizedDrift, WindowExperiment.numerator, Q, D, m,
    div_pow, mul_pow, sign_sq] using hdiv

private lemma geometric_sum_local (K : ℕ) :
    ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

lemma scaleMass_nonneg_local (K : ℕ) (k : Fin (K + 1)) : 0 ≤ scaleMass K k := by
  unfold scaleMass
  split
  · apply sub_nonneg.mpr
    calc
      ∑ i : Fin K, positiveScaleMass K (i.val + 1)
          ≤ ∑ i : Fin K, (1 / 2 : ℝ) ^ (i.val + 1) := by
        apply Finset.sum_le_sum
        intro i _
        unfold positiveScaleMass
        rw [pow_succ]
        have hK : (0 : ℝ) < K := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
        have hi : ((i.val + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast i.isLt
        have hdiv := (div_le_one hK).mpr hi
        have hpow : 0 ≤ (1 / 2 : ℝ) ^ (i.val + 1) := by positivity
        nlinarith
      _ = ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (i + 1) := by
        rw [Finset.sum_fin_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i hi
        simp [Finset.mem_range.mp hi]
      _ = 1 - (1 / 2 : ℝ) ^ K := geometric_sum_local K
      _ ≤ 1 := sub_le_self _ (by positivity)
  · unfold positiveScaleMass
    positivity

lemma scaleMass_le_one (K : ℕ) (k : Fin (K + 1)) : scaleMass K k ≤ 1 := by
  calc
    scaleMass K k ≤ ∑ j : Fin (K + 1), scaleMass K j := by
      apply Finset.single_le_sum
      · intro j hj
        exact scaleMass_nonneg_local K j
      · simp
    _ = 1 := sum_scaleMass K

lemma scaleMass_zero_le_three_quarters (K : ℕ) (hK : 0 < K) :
    scaleMass K (0 : Fin (K + 1)) ≤ 3 / 4 := by
  unfold scaleMass
  simp
  have hnonneg_i : ∀ i : Fin K, 0 ≤ positiveScaleMass K (i.val + 1) := by
    intro i
    unfold positiveScaleMass
    positivity
  have hterm : positiveScaleMass K 1 ≤ ∑ i : Fin K, positiveScaleMass K (i.val + 1) := by
    simpa using (Finset.single_le_sum (s := Finset.univ)
      (f := fun i : Fin K => positiveScaleMass K (i.val + 1))
      (by intro i hi; exact hnonneg_i i) (show (⟨0, hK⟩ : Fin K) ∈ Finset.univ by simp))
  have hval : positiveScaleMass K 1 = (1 / 4 : ℝ) * (1 + 1 / K) := by
    unfold positiveScaleMass
    norm_num
  have hval_ge : (1 / 4 : ℝ) ≤ positiveScaleMass K 1 := by
    rw [hval]
    have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
    nlinarith [one_div_pos.mpr hKreal]
  nlinarith

lemma scaleMass_le_width_div_quota (E : WindowExperiment) (hfit : E.Fits)
    (k : Fin (E.maxScale + 1)) (hk0 : k.val ≠ 0) :
    scaleMass E.maxScale k ≤ (E.width k.val : ℝ) / (E.quota : ℝ) := by
  have hk_le : k.val ≤ E.maxScale := Nat.le_of_lt_succ k.isLt
  have hKpos : (0 : ℝ) < E.maxScale := by exact_mod_cast hfit.2.2.1
  have hkdiv : (k.val : ℝ) / E.maxScale ≤ 1 := by
    exact (div_le_one hKpos).mpr (by exact_mod_cast hk_le)
  have hsm : scaleMass E.maxScale k ≤ (1 / 2 : ℝ) ^ k.val := by
    rw [scaleMass]
    simp only [if_neg hk0]
    unfold positiveScaleMass
    rw [pow_succ]
    have hp : 0 ≤ (1 / 2 : ℝ) ^ k.val := by positivity
    nlinarith
  have hwq : (E.width k.val : ℝ) * (2 : ℝ) ^ k.val = (E.quota : ℝ) := by
    exact_mod_cast width_mul_pow E k.val hk_le
  have hqpos : (0 : ℝ) < E.quota := by exact_mod_cast (quota_pos E hfit)
  have hpowprod : (2 : ℝ) ^ k.val * (1 / 2 : ℝ) ^ k.val = 1 := by
    rw [← mul_pow]
    norm_num
  have hwratio : (E.width k.val : ℝ) / (E.quota : ℝ) = (1 / 2 : ℝ) ^ k.val := by
    rw [div_eq_iff (ne_of_gt hqpos)]
    rw [← hwq]
    nlinarith
  rw [hwratio]
  exact hsm

lemma n_beta_sq_quota_le_m_sq (E : WindowExperiment) (hfit : E.Fits)
    (hbeta_pos : 0 < E.beta) (hbeta_le_a : E.beta ≤ E.effectiveAlpha) :
    (E.directions.length : ℝ) * E.beta ^ 2 * (E.quota : ℝ) ≤ (E.capacity : ℝ) ^ 2 := by
  have hnq : (E.directions.length : ℝ) ≤ (E.quota : ℝ) := by
    exact_mod_cast hfit.2.2.2.1
  have hqpos : (0 : ℝ) < E.quota := by exact_mod_cast (quota_pos E hfit)
  have hmq : E.effectiveAlpha * (E.quota : ℝ) = (E.capacity : ℝ) := by
    rw [WindowExperiment.effectiveAlpha]
    field_simp [ne_of_gt hqpos]
  have hb2 : E.beta ^ 2 ≤ E.effectiveAlpha ^ 2 := by
    nlinarith [hbeta_le_a, hbeta_pos, sq_nonneg (E.effectiveAlpha - E.beta)]
  have hmul : (E.directions.length : ℝ) * E.beta ^ 2 ≤
      (E.quota : ℝ) * E.effectiveAlpha ^ 2 := by
    exact mul_le_mul hnq hb2 (sq_nonneg E.beta) (by positivity)
  nlinarith

lemma moment_bound_of_pointwise (E : WindowExperiment) (hfit : E.Fits)
    (hne : 0 < E.directions.length) (hbeta_pos : 0 < E.beta)
    (hbeta_le_a : E.beta ≤ E.effectiveAlpha)
    (f : ℕ → Fin E.directions.length → ℝ)
    (hf_bound : ∀ k v, f k v ≤
      (8 * (E.arraySkew k (v.val / E.width k)) ^ 2 +
        2 * (skewOf E.directions : ℝ) ^ 2) / (E.capacity : ℝ) ^ 2) :
    E.moment (fun k v => f k.val v) ≤
      8 * E.effectiveAlpha / ((E.capacity : ℝ) * (E.directions.length : ℝ) * E.beta ^ 2) *
        (∑ k ∈ Finset.range (E.maxScale + 1), E.squaredSkews k) := by
  classical
  let D : ℝ := (skewOf E.directions : ℝ)
  let m : ℝ := E.capacity
  let nR : ℝ := E.directions.length
  let beta : ℝ := E.beta
  let K : ℕ := E.maxScale
  let coef : ℝ := 8 * E.effectiveAlpha / (m * nR * beta ^ 2)
  let first (k : ℕ) : ℝ := 8 * E.squaredSkews k / (nR * beta ^ 2 * (E.width k : ℝ))
  have hm_ne : m ≠ 0 := by
    dsimp [m]
    exact_mod_cast (ne_of_gt hfit.1)
  have hn_ne : nR ≠ 0 := by
    dsimp [nR]
    exact_mod_cast (ne_of_gt hne)
  have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta_pos
  have hw_ne (k : ℕ) : (E.width k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (width_pos E hfit k))
  have hn_pos : 0 < nR := by
    dsimp [nR]
    exact_mod_cast hne
  have hq_pos : (0 : ℝ) < E.quota := by exact_mod_cast (quota_pos E hfit)
  have hper (k : ℕ) : (∑ v : Fin E.directions.length, f k v) / nR ≤
      first k + 2 * D ^ 2 / m ^ 2 := by
    let Qv : Fin E.directions.length → ℝ := fun v => E.arraySkew k (v.val / E.width k)
    have hsumle : (∑ v : Fin E.directions.length, f k v) ≤
        ∑ v : Fin E.directions.length, (8 * Qv v ^ 2 + 2 * D ^ 2) / m ^ 2 := by
      apply Finset.sum_le_sum
      intro v hv
      simpa [Qv, D, m] using hf_bound k v
    have hsum_eval : (∑ v : Fin E.directions.length,
        (8 * Qv v ^ 2 + 2 * D ^ 2) / m ^ 2) =
        (8 * (∑ v : Fin E.directions.length, Qv v ^ 2) + 2 * nR * D ^ 2) / m ^ 2 := by
      rw [← Finset.sum_div]
      congr 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      simp [nR]
      ring
    have hQ := sum_arraySkew_sq_le E hfit k
    have hnum : 8 * (∑ v : Fin E.directions.length, Qv v ^ 2) + 2 * nR * D ^ 2 ≤
        8 * ((E.capacity : ℝ) ^ 2 / (E.beta ^ 2 * E.width k) * E.squaredSkews k) +
          2 * nR * D ^ 2 := by
      gcongr
    have hsum_bound : (∑ v : Fin E.directions.length, f k v) ≤
        (8 * ((E.capacity : ℝ) ^ 2 / (E.beta ^ 2 * E.width k) * E.squaredSkews k) +
          2 * nR * D ^ 2) / m ^ 2 := by
      calc
        (∑ v : Fin E.directions.length, f k v) ≤
            ∑ v : Fin E.directions.length, (8 * Qv v ^ 2 + 2 * D ^ 2) / m ^ 2 := hsumle
        _ = (8 * (∑ v : Fin E.directions.length, Qv v ^ 2) + 2 * nR * D ^ 2) / m ^ 2 := hsum_eval
        _ ≤ (8 * ((E.capacity : ℝ) ^ 2 / (E.beta ^ 2 * E.width k) * E.squaredSkews k) +
              2 * nR * D ^ 2) / m ^ 2 := by
              gcongr
    have hdiv : (∑ v : Fin E.directions.length, f k v) / nR ≤
        ((8 * ((E.capacity : ℝ) ^ 2 / (E.beta ^ 2 * E.width k) * E.squaredSkews k) +
          2 * nR * D ^ 2) / m ^ 2) / nR := by
      gcongr
    calc
      (∑ v : Fin E.directions.length, f k v) / nR ≤
          ((8 * ((E.capacity : ℝ) ^ 2 / (E.beta ^ 2 * E.width k) * E.squaredSkews k) +
            2 * nR * D ^ 2) / m ^ 2) / nR := hdiv
      _ = first k + 2 * D ^ 2 / m ^ 2 := by
          simp [first, m, nR, beta, D]
          field_simp [m, hm_ne, hn_ne, hbeta_ne, hw_ne k]
  have hcoef_eq : coef = 8 / (nR * beta ^ 2 * (E.quota : ℝ)) := by
    simp [coef, m, nR, beta, WindowExperiment.effectiveAlpha]
    field_simp [m, hm_ne, ne_of_gt hq_pos]
  have hfirst : (∑ k : Fin (K + 1), scaleMass K k * first k.val) ≤
      (3 / 4 : ℝ) * coef * D ^ 2 + coef * (∑ i : Fin K, E.squaredSkews i.succ.val) := by
    rw [Fin.sum_univ_succ]
    have hf0 : first 0 = coef * D ^ 2 := by
      simp [first, coef, m, nR, beta, squaredSkews_zero E hfit hne,
        WindowExperiment.effectiveAlpha, WindowExperiment.quota]
      field_simp [m, hm_ne, ne_of_gt hq_pos]
      ring
    have hterm0 : scaleMass K (0 : Fin (K + 1)) * first 0 ≤
        (3 / 4 : ℝ) * coef * D ^ 2 := by
      have hp0 := scaleMass_zero_le_three_quarters K hfit.2.2.1
      have hcoef_nonneg : 0 ≤ coef := by
        dsimp [coef, m, nR, beta, WindowExperiment.effectiveAlpha]
        positivity
      calc
        scaleMass K 0 * first 0 = scaleMass K 0 * (coef * D ^ 2) := by rw [hf0]
        _ ≤ (3 / 4 : ℝ) * (coef * D ^ 2) :=
          mul_le_mul_of_nonneg_right hp0 (mul_nonneg hcoef_nonneg (sq_nonneg D))
        _ = (3 / 4 : ℝ) * coef * D ^ 2 := by ring
    have hterms (i : Fin K) : scaleMass K i.succ * first i.succ.val ≤
        coef * E.squaredSkews i.succ.val := by
      have hp := scaleMass_le_width_div_quota E hfit i.succ (by simp)
      have hf_eq : first i.succ.val =
          coef * (E.quota : ℝ) / (E.width i.succ.val : ℝ) * E.squaredSkews i.succ.val := by
        rw [hcoef_eq]
        simp [first, nR, beta]
        field_simp [hn_ne, hbeta_ne, hw_ne i.succ.val]
      rw [hf_eq]
      calc
        scaleMass K i.succ *
            (coef * (E.quota : ℝ) / (E.width i.succ.val : ℝ) * E.squaredSkews i.succ.val)
            = (coef * E.squaredSkews i.succ.val) *
                (scaleMass K i.succ * (E.quota : ℝ) / (E.width i.succ.val : ℝ)) := by ring
        _ ≤ (coef * E.squaredSkews i.succ.val) * 1 := by
              have hwpos : (0 : ℝ) < E.width i.succ.val := by
                exact_mod_cast (width_pos E hfit i.succ.val)
              have hp' : scaleMass K i.succ * (E.quota : ℝ) ≤ (E.width i.succ.val : ℝ) := by
                field_simp [ne_of_gt hq_pos] at hp
                exact hp
              have haux : scaleMass K i.succ * (E.quota : ℝ) / (E.width i.succ.val : ℝ) ≤ 1 :=
                (div_le_one hwpos).mpr hp'
              have hcoef_nonneg : 0 ≤ coef := by
                rw [hcoef_eq]
                positivity
              have hS_nonneg : 0 ≤ E.squaredSkews i.succ.val := by
                rw [WindowExperiment.squaredSkews]
                exact Finset.sum_nonneg (fun j hj => sq_nonneg _)
              exact mul_le_mul_of_nonneg_left haux (mul_nonneg hcoef_nonneg hS_nonneg)
        _ = coef * E.squaredSkews i.succ.val := by ring
    calc
      scaleMass K 0 * first 0 + ∑ i : Fin K, scaleMass K i.succ * first i.succ.val
          ≤ (3 / 4 : ℝ) * coef * D ^ 2 +
              ∑ i : Fin K, coef * E.squaredSkews i.succ.val :=
            add_le_add hterm0 (Finset.sum_le_sum (fun i hi => hterms i))
      _ = (3 / 4 : ℝ) * coef * D ^ 2 + coef * (∑ i : Fin K, E.squaredSkews i.succ.val) := by
            rw [Finset.mul_sum]
  have hconst : 2 * D ^ 2 / m ^ 2 ≤ (1 / 4 : ℝ) * coef * D ^ 2 := by
    have hnq := n_beta_sq_quota_le_m_sq E hfit hbeta_pos hbeta_le_a
    rw [hcoef_eq]
    have hden_pos : 0 < nR * beta ^ 2 * (E.quota : ℝ) := by positivity
    have hden_le : nR * beta ^ 2 * (E.quota : ℝ) ≤ m ^ 2 := by
      simpa [m, beta, nR] using hnq
    have hrecip : 1 / m ^ 2 ≤ 1 / (nR * beta ^ 2 * (E.quota : ℝ)) := by
      exact one_div_le_one_div_of_le hden_pos hden_le
    have hmul := mul_le_mul_of_nonneg_left hrecip (show 0 ≤ 2 * D ^ 2 by positivity)
    calc
      2 * D ^ 2 / m ^ 2 = 2 * D ^ 2 * (1 / m ^ 2) := by ring
      _ ≤ 2 * D ^ 2 * (1 / (nR * beta ^ 2 * (E.quota : ℝ))) := hmul
      _ = (1 / 4 : ℝ) * (8 / (nR * beta ^ 2 * (E.quota : ℝ))) * D ^ 2 := by ring
  calc
    E.moment (fun k v => f k.val v) =
        ∑ k : Fin (K + 1), scaleMass K k * ((∑ v : Fin E.directions.length, f k v) / nR) := by
      rfl
    _ ≤ ∑ k : Fin (K + 1), scaleMass K k * (first k.val + 2 * D ^ 2 / m ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (hper k.val) (scaleMass_nonneg_local K k)
    _ = (∑ k : Fin (K + 1), scaleMass K k * first k.val) +
        (∑ k : Fin (K + 1), scaleMass K k * (2 * D ^ 2 / m ^ 2)) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
    _ = (∑ k : Fin (K + 1), scaleMass K k * first k.val) + 2 * D ^ 2 / m ^ 2 := by
      congr 1
      rw [← Finset.sum_mul, sum_scaleMass]
      ring
    _ ≤ ((3 / 4 : ℝ) * coef * D ^ 2 + coef * (∑ i : Fin K, E.squaredSkews i.succ.val)) +
        2 * D ^ 2 / m ^ 2 := by
      gcongr
    _ ≤ coef * D ^ 2 + coef * (∑ i : Fin K, E.squaredSkews i.succ.val) := by
      nlinarith
    _ = coef * (∑ k ∈ Finset.range (K + 1), E.squaredSkews k) := by
      have hrange : (∑ k ∈ Finset.range (K + 1), E.squaredSkews k) =
          ∑ k : Fin (K + 1), E.squaredSkews k.val := by
        rw [Finset.sum_fin_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j hj
        simp [Finset.mem_range.mp hj]
      rw [hrange, Fin.sum_univ_succ]
      simp [K, D, squaredSkews_zero E hfit hne]
      ring
    _ = 8 * E.effectiveAlpha / ((E.capacity : ℝ) * (E.directions.length : ℝ) * E.beta ^ 2) *
        (∑ k ∈ Finset.range (E.maxScale + 1), E.squaredSkews k) := by
      rfl

lemma abs_driftError_le (E : WindowExperiment) (hfit : E.Fits) (k : ℕ)
    (hbeta_pos : 0 < E.beta) (hbeta600 : 600 ≤ E.beta)
    (v : Fin E.directions.length) :
    |E.driftError k v| ≤
      (8 * (E.arraySkew k (v.val / E.width k)) ^ 2 +
        2 * (skewOf E.directions : ℝ) ^ 2) / (E.capacity : ℝ) ^ 2 := by
  classical
  let d : ℝ := (sign (E.directions.get v) : ℝ)
  let Q : ℝ := E.arraySkew k (v.val / E.width k)
  let D : ℝ := (skewOf E.directions : ℝ)
  let m : ℝ := E.capacity
  let N : ℝ := d * (2 * (1 - E.finalFree) * Q - D)
  let q : ℝ := |Q|
  let Da : ℝ := |D|
  have hm_pos : 0 < m := by
    dsimp [m]
    exact_mod_cast hfit.1
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hd_abs : |d| = 1 := by
    dsimp [d]
    exact abs_sign _
  have hq_le : q ≤ m / E.beta := by
    dsimp [q, Q, m]
    exact arraySkew_abs_le E hfit hbeta_pos k (v.val / E.width k)
  have hdQ_ge : -q ≤ d * Q := by
    have h1 : |d * Q| = q := by
      rw [abs_mul, hd_abs, one_mul]
    rw [← h1]
    exact neg_abs_le (d * Q)
  have hFF0 : 0 ≤ 1 - E.finalFree := one_sub_finalFree_nonneg E hfit
  have hFF1 : 1 - E.finalFree ≤ 1 := one_sub_finalFree_le_one E hfit
  have hnum_abs : |N| ≤ 2 * q + Da := by
    have h1 : |N| = |2 * (1 - E.finalFree) * Q - D| := by
      dsimp [N]
      rw [abs_mul, hd_abs, one_mul]
    rw [h1]
    calc
      |2 * (1 - E.finalFree) * Q - D| = |(2 * (1 - E.finalFree) * Q) + (-D)| := by ring_nf
      _ ≤ |2 * (1 - E.finalFree) * Q| + |-D| := abs_add_le _ _
      _ = 2 * (1 - E.finalFree) * q + Da := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hFF0,
              abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      _ ≤ 2 * q + Da := by
            gcongr
            nlinarith [hFF1]
  have hden_pos : 0 < m + 2 * d * Q := by
    have hqb : q * E.beta ≤ m := by
      have h := mul_le_mul_of_nonneg_right hq_le (le_of_lt hbeta_pos)
      field_simp [ne_of_gt hbeta_pos] at h
      exact h
    have h2q_le : 2 * q ≤ 2 * (m / E.beta) := by gcongr
    have hfrac : 2 / E.beta < 1 := by
      rw [div_lt_one hbeta_pos]
      linarith
    have h2m_lt : 2 * (m / E.beta) < m := by
      calc
        2 * (m / E.beta) = m * (2 / E.beta) := by ring
        _ < m * 1 := mul_lt_mul_of_pos_left hfrac hm_pos
        _ = m := by ring
    nlinarith [hdQ_ge, h2q_le, h2m_lt]
  have hdiff : E.driftError k v = -(N * (2 * d * Q)) / (m * (m + 2 * d * Q)) := by
    rw [WindowExperiment.driftError, WindowExperiment.drift, WindowExperiment.normalizedDrift]
    change N / (m + 2 * d * Q) - N / m = _
    field_simp [hm_ne, ne_of_gt hden_pos]
    ring
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos (mul_pos hm_pos hden_pos)]
  have h2dq : |2 * d * Q| = 2 * q := by
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num), hd_abs]
    dsimp [q]
    ring
  rw [h2dq]
  have h2Dq : 2 * Da * q ≤ Da ^ 2 + q ^ 2 := by
    nlinarith [sq_nonneg (Da - q)]
  have hpoly : E.beta * ((2 * q + Da) * (2 * q)) ≤
      (E.beta - 2) * (8 * q ^ 2 + 2 * Da ^ 2) := by
    have hDqb := mul_le_mul_of_nonneg_left h2Dq (le_of_lt hbeta_pos)
    nlinarith [hDqb, sq_nonneg q, sq_nonneg Da, hbeta600]
  have hden_lb : m ^ 2 * (E.beta - 2) / E.beta ≤ m * (m + 2 * d * Q) := by
    have hbne : E.beta ≠ 0 := ne_of_gt hbeta_pos
    have hqb : q * E.beta ≤ m := by
      have h := mul_le_mul_of_nonneg_right hq_le (le_of_lt hbeta_pos)
      field_simp [hbne] at h
      exact h
    have hden1 : m * (E.beta - 2) / E.beta ≤ m + 2 * d * Q := by
      field_simp [hbne]
      nlinarith [hdQ_ge, hqb]
    have hmul := mul_le_mul_of_nonneg_left hden1 (le_of_lt hm_pos)
    calc
      m ^ 2 * (E.beta - 2) / E.beta = m * (m * (E.beta - 2) / E.beta) := by ring
      _ ≤ m * (m + 2 * d * Q) := hmul
  have hbm2pos : 0 < E.beta - 2 := by linarith
  have hden1_pos : 0 < m ^ 2 * (E.beta - 2) / E.beta := by positivity
  have hrecip : 1 / (m * (m + 2 * d * Q)) ≤ 1 / (m ^ 2 * (E.beta - 2) / E.beta) := by
    exact one_div_le_one_div_of_le hden1_pos hden_lb
  calc
    |N| * (2 * q) / (m * (m + 2 * d * Q))
        ≤ ((2 * q + Da) * (2 * q)) / (m * (m + 2 * d * Q)) := by
          gcongr
    _ = ((2 * q + Da) * (2 * q)) * (1 / (m * (m + 2 * d * Q))) := by ring
    _ ≤ ((2 * q + Da) * (2 * q)) * (1 / (m ^ 2 * (E.beta - 2) / E.beta)) := by
          gcongr
    _ ≤ (8 * q ^ 2 + 2 * Da ^ 2) / m ^ 2 := by
          have hbne : E.beta ≠ 0 := ne_of_gt hbeta_pos
          have hbm2ne : E.beta - 2 ≠ 0 := by linarith
          field_simp [hm_ne, hbne, hbm2ne]
          ring_nf at hpoly ⊢
          nlinarith [hpoly]
    _ = (8 * (E.arraySkew k (v.val / E.width k)) ^ 2 +
          2 * (skewOf E.directions : ℝ) ^ 2) / (E.capacity : ℝ) ^ 2 := by
          simp [q, Da, Q, D, m, sq_abs]

end NearlyOptimalListLabeling.WindowExperiment

set_option maxHeartbeats 800000

open NearlyOptimalListLabeling
open NearlyOptimalListLabeling.WindowExperiment

namespace NearlyOptimalListLabeling.WindowExperiment

lemma abs_driftError_le_norm_third (E : WindowExperiment) (hfit : E.Fits) (k : ℕ)
    (hbeta_pos : 0 < E.beta) (hbetaK : 1000 * E.maxScale ≤ E.beta)
    (v : Fin E.directions.length) :
    |E.driftError k v| ≤ |E.normalizedDrift k v| / 3 := by
  classical
  let d : ℝ := (sign (E.directions.get v) : ℝ)
  let Q : ℝ := E.arraySkew k (v.val / E.width k)
  let D : ℝ := (skewOf E.directions : ℝ)
  let m : ℝ := E.capacity
  let N : ℝ := d * (2 * (1 - E.finalFree) * Q - D)
  let q : ℝ := |Q|
  have hm_pos : 0 < m := by
    dsimp [m]
    exact_mod_cast hfit.1
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hd_abs : |d| = 1 := by
    dsimp [d]
    exact abs_sign _
  have hq_le : q ≤ m / E.beta := by
    dsimp [q, Q, m]
    exact arraySkew_abs_le E hfit hbeta_pos k (v.val / E.width k)
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    positivity
  have hdQ_ge : -q ≤ d * Q := by
    have h1 : |d * Q| = q := by
      rw [abs_mul, hd_abs, one_mul]
    rw [← h1]
    exact neg_abs_le (d * Q)
  have hKpos : 0 < E.maxScale := hfit.2.2.1
  have hbeta8 : (8 : ℝ) ≤ E.beta := by
    have hKreal : (1 : ℝ) ≤ E.maxScale := by exact_mod_cast hKpos
    nlinarith
  have h8q : 8 * q ≤ m := by
    have hqb : q * E.beta ≤ m := by
      have h := mul_le_mul_of_nonneg_right hq_le (le_of_lt hbeta_pos)
      field_simp [ne_of_gt hbeta_pos] at h
      exact h
    nlinarith [hqb, hbeta8, hq_nonneg]
  have hden_ge_6q : 6 * q ≤ m + 2 * d * Q := by
    nlinarith [hdQ_ge, h8q]
  have hden_pos : 0 < m + 2 * d * Q := by
    nlinarith [hden_ge_6q, hq_nonneg, hm_pos]
  have hdiff : E.driftError k v = -(N * (2 * d * Q)) / (m * (m + 2 * d * Q)) := by
    rw [WindowExperiment.driftError, WindowExperiment.drift, WindowExperiment.normalizedDrift]
    change N / (m + 2 * d * Q) - N / m = _
    field_simp [hm_ne, ne_of_gt hden_pos]
    ring
  have h2dq : |2 * d * Q| = 2 * q := by
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num), hd_abs]
    dsimp [q]
    ring
  have hmain : |N| * (2 * q) / (m * (m + 2 * d * Q)) ≤ |N| / (3 * m) := by
    have hmul := mul_le_mul_of_nonneg_left hden_ge_6q (abs_nonneg N)
    field_simp [hm_ne, ne_of_gt hden_pos]
    nlinarith [hmul]
  have hΛ : |E.normalizedDrift k v| = |N| / m := by
    simp [WindowExperiment.normalizedDrift, WindowExperiment.numerator, N, m, abs_div,
      d, Q, D]
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos (mul_pos hm_pos hden_pos), h2dq]
  rw [hΛ]
  calc
    |N| * (2 * q) / (m * (m + 2 * d * Q)) ≤ |N| / (3 * m) := hmain
    _ = (|N| / m) / 3 := by ring

lemma moment_mono (E : WindowExperiment) (_hfit : E.Fits)
    (hne : 0 < E.directions.length) {f g : Fin (E.maxScale + 1) → Fin E.directions.length → ℝ}
    (h : ∀ k v, f k v ≤ g k v) : E.moment f ≤ E.moment g := by
  classical
  have hn_nonneg : 0 ≤ (E.directions.length : ℝ) := by positivity
  rw [WindowExperiment.moment, WindowExperiment.moment]
  apply Finset.sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (scaleMass_nonneg_local E.maxScale k)
  apply div_le_div_of_nonneg_right _ hn_nonneg
  apply Finset.sum_le_sum
  intro v hv
  exact h k v

lemma moment_sub (E : WindowExperiment) {f g : Fin (E.maxScale + 1) → Fin E.directions.length → ℝ} :
    E.moment (fun k v => f k v - g k v) = E.moment f - E.moment g := by
  classical
  rw [WindowExperiment.moment, WindowExperiment.moment, WindowExperiment.moment]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_sub_distrib]
  ring

lemma moment_const_mul (E : WindowExperiment) (c : ℝ)
    {f : Fin (E.maxScale + 1) → Fin E.directions.length → ℝ} :
    E.moment (fun k v => c * f k v) = c * E.moment f := by
  classical
  rw [WindowExperiment.moment, WindowExperiment.moment]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.mul_sum]
  ring

lemma moment_drift_lower (E : WindowExperiment) (hfit : E.Fits)
    (hne : 0 < E.directions.length) :
    E.moment (fun k v => E.normalizedDrift k.val v) -
        E.moment (fun k v => |E.driftError k.val v|) ≤
      E.moment (fun k v => E.drift k.val v) := by
  have hmono := moment_mono E hfit hne
    (f := fun k v => E.normalizedDrift k.val v - |E.driftError k.val v|)
    (g := fun k v => E.drift k.val v)
    (by
      intro k v
      have hdiff : E.drift k.val v - E.normalizedDrift k.val v = E.driftError k.val v := by
        simp [WindowExperiment.driftError]
      have hneg : -|E.driftError k.val v| ≤ E.driftError k.val v := neg_abs_le _
      nlinarith)
  rw [moment_sub] at hmono
  exact hmono

lemma moment_drift_sq_upper (E : WindowExperiment) (hfit : E.Fits)
    (hne : 0 < E.directions.length) (hbeta_pos : 0 < E.beta)
    (hbetaK : 1000 * E.maxScale ≤ E.beta) :
    E.moment (fun k v => E.drift k.val v ^ 2) ≤
      2 * E.moment (fun k v => E.normalizedDrift k.val v ^ 2) := by
  have hmono := moment_mono E hfit hne
    (f := fun k v => E.drift k.val v ^ 2)
    (g := fun k v => 2 * E.normalizedDrift k.val v ^ 2)
    (by
      intro k v
      let L : ℝ := E.normalizedDrift k.val v
      let eps : ℝ := E.driftError k.val v
      have heps : |eps| ≤ |L| / 3 := by
        dsimp [eps, L]
        exact abs_driftError_le_norm_third E hfit k.val hbeta_pos hbetaK v
      have hsum : E.drift k.val v = L + eps := by
        dsimp [L, eps]
        simp [WindowExperiment.driftError]
      have habs : |E.drift k.val v| ≤ (4 / 3 : ℝ) * |L| := by
        rw [hsum]
        calc
          |L + eps| ≤ |L| + |eps| := abs_add_le _ _
          _ ≤ |L| + |L| / 3 := by gcongr
          _ = (4 / 3 : ℝ) * |L| := by ring
      calc
        E.drift k.val v ^ 2 = |E.drift k.val v| ^ 2 := by rw [sq_abs]
        _ ≤ ((4 / 3 : ℝ) * |L|) ^ 2 := by gcongr
        _ = (16 / 9 : ℝ) * L ^ 2 := by
              rw [show ((4 / 3 : ℝ) * |L|) ^ 2 = (16 / 9 : ℝ) * |L| ^ 2 by ring, sq_abs]
        _ ≤ 2 * L ^ 2 := by nlinarith [sq_nonneg L])
  rw [moment_const_mul] at hmono
  exact hmono

lemma sum_pairedSkews_eq (E : WindowExperiment) (hfit : E.Fits) :
    2 * (∑ k ∈ Finset.Icc 1 E.maxScale, E.pairedSkews k) =
      E.squaredSkews 0 - E.squaredSkews E.maxScale := by
  have h := proposition20 E hfit.2.1 (h := 0) (l := E.maxScale) hfit.2.2.1 le_rfl
  have hset : Finset.Ioc 0 E.maxScale = Finset.Icc 1 E.maxScale := by
    ext k
    simp [Finset.mem_Ioc, Finset.mem_Icc, Nat.succ_le_iff]
  rw [hset] at h
  linarith

lemma weighted_skew_identity_aux (E : WindowExperiment) (hfit : E.Fits) :
    ∀ K ≤ E.maxScale,
      (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * E.pairedSkews k) =
        (1 / 2 : ℝ) * (∑ j ∈ Finset.range (K + 1), E.squaredSkews j) -
          ((K + 1 : ℕ) : ℝ) / 2 * E.squaredSkews K := by
  intro K hK
  induction K with
  | zero => simp
  | succ K ih =>
      have hK_le : K ≤ E.maxScale := by omega
      have hih := ih hK_le
      have hstep := proposition20 E hfit.2.1 (h := K) (l := K + 1) (by omega) (by omega)
      have hset : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext k
        simp [Finset.mem_Icc]
        omega
      have hnot : K + 1 ∉ Finset.Icc 1 K := by
        simp [Finset.mem_Icc]
      rw [hset, Finset.sum_insert hnot]
      rw [hih]
      rw [Finset.sum_range_succ]
      rw [show K + 1 + 1 = (K + 1) + 1 by omega, Finset.sum_range_succ]
      have hset2 : Finset.Ioc K (K + 1) = {K + 1} := by
        ext k
        simp
      rw [hset2, Finset.sum_singleton] at hstep
      have hR : E.pairedSkews (K + 1) = (E.squaredSkews K - E.squaredSkews (K + 1)) / 2 := by
        linarith
      rw [hR]
      rw [Finset.sum_range_succ]
      norm_num
      ring

lemma weighted_skew_identity (E : WindowExperiment) (hfit : E.Fits) :
    (∑ k ∈ Finset.Icc 1 E.maxScale, (k : ℝ) * E.pairedSkews k) =
      (1 / 2 : ℝ) * (∑ j ∈ Finset.range (E.maxScale + 1), E.squaredSkews j) -
        ((E.maxScale + 1 : ℕ) : ℝ) / 2 * E.squaredSkews E.maxScale := by
  exact weighted_skew_identity_aux E hfit E.maxScale le_rfl

lemma sum_window_length (E : WindowExperiment) (hfit : E.Fits) (k : ℕ) :
    (∑ j ∈ Finset.range (E.windowCount k), (E.window k j).length) =
      E.directions.length := by
  classical
  let g : Fin E.directions.length → Fin (E.windowCount k) :=
    fun v => ⟨v.val / E.width k, div_lt_windowCount E hfit k v⟩
  have hf := Finset.sum_fiberwise (Finset.univ : Finset (Fin E.directions.length)) g
    (fun _ => (1 : ℕ))
  have hcard (j : Fin (E.windowCount k)) :
      (∑ v ∈ (Finset.univ.filter fun v : Fin E.directions.length => g v = j), (1 : ℕ)) =
        (E.window k j.val).length := by
    have hfilter : (Finset.univ.filter fun v : Fin E.directions.length => g v = j) =
        (Finset.univ.filter fun v : Fin E.directions.length => v.val / E.width k = j.val) := by
      ext v
      simp [g, Fin.ext_iff]
    rw [hfilter]
    simp [fiber_card_eq_window_length E hfit k j]
  have hfin : (∑ j : Fin (E.windowCount k), (E.window k j.val).length) =
      E.directions.length := by
    calc
      (∑ j : Fin (E.windowCount k), (E.window k j.val).length)
          = ∑ j : Fin (E.windowCount k),
              ∑ v ∈ (Finset.univ.filter fun v : Fin E.directions.length => g v = j), (1 : ℕ) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [hcard j]
      _ = ∑ v : Fin E.directions.length, (1 : ℕ) := hf
      _ = E.directions.length := by simp
  rw [Finset.sum_fin_eq_sum_range] at hfin
  calc
    (∑ j ∈ Finset.range (E.windowCount k), (E.window k j).length)
        = ∑ j ∈ Finset.range (E.windowCount k),
            (if h : j < E.windowCount k then (E.window k j).length else 0) := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [Finset.mem_range.mp hj]
    _ = E.directions.length := hfin

lemma squaredSkews_le (E : WindowExperiment) (hfit : E.Fits) (k : ℕ) (hkK : k ≤ E.maxScale) :
    E.squaredSkews k ≤
      (E.capacity : ℝ) * (E.directions.length : ℝ) /
        (E.effectiveAlpha * (2 : ℝ) ^ k) := by
  classical
  have hq_pos : (0 : ℝ) < E.quota := by exact_mod_cast (quota_pos E hfit)
  have hm_ne : (E.capacity : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hfit.1)
  have hD (j : ℕ) : (E.insertionSkew k j : ℝ) ^ 2 ≤
      ((E.window k j).length : ℝ) * (E.width k : ℝ) := by
    have hDabs : |(E.insertionSkew k j : ℝ)| ≤ (E.window k j).length := by
      rw [WindowExperiment.insertionSkew, skewOf_eq_sum_sign]
      calc
        |∑ t : Fin (E.window k j).length, (sign ((E.window k j).get t) : ℝ)|
            ≤ ∑ t : Fin (E.window k j).length, |(sign ((E.window k j).get t) : ℝ)| := by
              exact Finset.abs_sum_le_sum_abs _ _
        _ = (E.window k j).length := by simp [abs_sign]
    have hlen_le : (E.window k j).length ≤ E.width k := by
      simp [WindowExperiment.window, List.length_take]
    have hsq : (E.insertionSkew k j : ℝ) ^ 2 ≤ ((E.window k j).length : ℝ) ^ 2 := by
      rw [← sq_abs]
      gcongr
    have hlen_nonneg : 0 ≤ ((E.window k j).length : ℝ) := by positivity
    have hlen_le_real : ((E.window k j).length : ℝ) ≤ (E.width k : ℝ) := by exact_mod_cast hlen_le
    nlinarith
  calc
    E.squaredSkews k = ∑ j ∈ Finset.range (E.windowCount k),
        (E.insertionSkew k j : ℝ) ^ 2 := by rfl
    _ ≤ ∑ j ∈ Finset.range (E.windowCount k),
        ((E.window k j).length : ℝ) * (E.width k : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          exact hD j
    _ = (E.width k : ℝ) *
        (∑ j ∈ Finset.range (E.windowCount k), ((E.window k j).length : ℝ)) := by
          rw [← Finset.sum_mul]
          ring
    _ = (E.width k : ℝ) * (E.directions.length : ℝ) := by
          rw [show (∑ j ∈ Finset.range (E.windowCount k), ((E.window k j).length : ℝ)) =
            (E.directions.length : ℝ) by exact_mod_cast sum_window_length E hfit k]
    _ = (E.capacity : ℝ) * (E.directions.length : ℝ) /
        (E.effectiveAlpha * (2 : ℝ) ^ k) := by
          have hwq : (E.width k : ℝ) * (2 : ℝ) ^ k = (E.quota : ℝ) := by
            exact_mod_cast width_mul_pow E k hkK
          have hmq : E.effectiveAlpha * (E.quota : ℝ) = (E.capacity : ℝ) := by
            rw [WindowExperiment.effectiveAlpha]
            field_simp [ne_of_gt hq_pos]
          have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
          have ha : E.effectiveAlpha ≠ 0 := by
            rw [WindowExperiment.effectiveAlpha]
            positivity
          field_simp [hpow, ha, hm_ne]
          have hmul := congrArg (fun x : ℝ => x * E.effectiveAlpha * (E.directions.length : ℝ)) hwq
          nlinarith [hmul, hmq]

lemma moment_normalizedDrift_lower (E : WindowExperiment) (hfit : E.Fits)
    (hne : 0 < E.directions.length) (hbetaK : 1000 * E.maxScale ≤ E.beta)
    (halpha : 100 * E.beta ≤ E.effectiveAlpha) (hdense : E.initialFree ≤ 1 / 2) :
    E.effectiveAlpha /
          (4 * (E.directions.length : ℝ) * (E.capacity : ℝ) * E.beta * E.maxScale) *
        (∑ j ∈ Finset.range (E.maxScale + 1), E.squaredSkews j) -
        (1 / 2 : ℝ) ^ E.maxScale ≤
      E.moment (fun k v => E.normalizedDrift k.val v) := by
  classical
  let K : ℕ := E.maxScale
  let m : ℝ := E.capacity
  let nR : ℝ := E.directions.length
  let a : ℝ := E.effectiveAlpha
  let beta : ℝ := E.beta
  let T : ℝ := ∑ j ∈ Finset.range (K + 1), E.squaredSkews j
  let S0 : ℝ := E.squaredSkews 0
  let SK : ℝ := E.squaredSkews K
  let B : ℝ := ∑ k ∈ Finset.Icc 1 K, (1 + (k : ℝ) / K) * E.pairedSkews k
  have hKpos : 0 < K := hfit.2.2.1
  have hKreal : 0 < (K : ℝ) := by exact_mod_cast hKpos
  have hKreal1 : (1 : ℝ) ≤ K := by exact_mod_cast (Nat.succ_le_of_lt hKpos)
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKreal
  have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast hfit.1
  have hn_pos : 0 < nR := by dsimp [nR]; exact_mod_cast hne
  have ha8 : 8 * beta ≤ a := by
    change 100 * beta ≤ a at halpha
    nlinarith
  have ha_pos : 0 < a := by nlinarith
  have hbetaK' : (1000 : ℝ) * (K : ℝ) ≤ beta := by
    change (1000 : ℝ) * (E.maxScale : ℝ) ≤ E.beta at hbetaK
    exact hbetaK
  have hbeta_pos : 0 < beta := by nlinarith
  have hbeta600 : (600 : ℝ) ≤ beta := by nlinarith [hbetaK', hKreal1]
  have h19 := lemma19 E hfit hne hbeta600 halpha
  have hmean : E.moment (fun k v => E.normalizedDrift k.val v) =
      a * (1 - E.finalFree) / (m * nR * beta) * B - S0 / (nR * m) := by
    simpa [K, m, nR, a, beta, B, T, S0] using h19.1
  have h1F_ge : (1 / 2 : ℝ) ≤ 1 - E.finalFree := by
    have hinit : 1 - E.initialFree = (E.initialCount : ℝ) / m := by
      change 1 - E.initialFree = (E.initialCount : ℝ) / (E.capacity : ℝ)
      simp [WindowExperiment.initialFree]
    have hfin : 1 - E.finalFree = ((E.initialCount + E.directions.length : ℕ) : ℝ) / m := by
      change 1 - E.finalFree = ((E.initialCount + E.directions.length : ℕ) : ℝ) / (E.capacity : ℝ)
      exact one_sub_finalFree_eq E
    have hinit_ge : (1 / 2 : ℝ) ≤ (E.initialCount : ℝ) / m := by
      have htmp : (1 / 2 : ℝ) ≤ 1 - E.initialFree := by linarith
      rwa [hinit] at htmp
    rw [hfin]
    apply le_trans hinit_ge
    apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
    exact_mod_cast Nat.le_add_right E.initialCount E.directions.length
  have h1F_le : 1 - E.finalFree ≤ 1 := by
    exact one_sub_finalFree_le_one E hfit
  have hsumR : (∑ k ∈ Finset.Icc 1 K, E.pairedSkews k) = (S0 - SK) / 2 := by
    have h := sum_pairedSkews_eq E hfit
    change (∑ k ∈ Finset.Icc 1 K, E.pairedSkews k) =
      (E.squaredSkews 0 - E.squaredSkews K) / 2
    linarith
  have hweighted := weighted_skew_identity E hfit
  have hB_eq : B = (S0 - SK) / 2 + (1 / (K : ℝ)) * ((1 / 2 : ℝ) * T - ((K + 1 : ℕ) : ℝ) / 2 * SK) := by
    have hsplit : B = (∑ k ∈ Finset.Icc 1 K, E.pairedSkews k) +
        (1 / (K : ℝ)) * (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * E.pairedSkews k) := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      field_simp [hKne]
    rw [hsplit, hsumR, hweighted]
  have hB_lower : B ≥ S0 / 2 + T / (2 * (K : ℝ)) - 2 * SK := by
    rw [hB_eq]
    have hcoef : ((2 * (K : ℝ) + 1) / (2 * (K : ℝ))) ≤ 2 := by
      field_simp [hKne]
      nlinarith [hKreal1]
    have hSK_nonneg : 0 ≤ SK := by
      dsimp [SK]
      rw [WindowExperiment.squaredSkews]
      exact Finset.sum_nonneg (fun j hj => sq_nonneg _)
    have hrewrite : (S0 - SK) / 2 + (1 / (K : ℝ)) *
          ((1 / 2 : ℝ) * T - ((K + 1 : ℕ) : ℝ) / 2 * SK) =
        S0 / 2 + T / (2 * (K : ℝ)) - ((2 * (K : ℝ) + 1) / (2 * (K : ℝ))) * SK := by
      field_simp [hKne]
      norm_num
      ring
    rw [hrewrite]
    nlinarith [hcoef, hSK_nonneg]
  have hcle0 : a / 2 ≤ a * (1 - E.finalFree) := by nlinarith [h1F_ge, ha_pos]
  have hcle : a / (2 * m * nR * beta) ≤ a * (1 - E.finalFree) / (m * nR * beta) := by
    calc
      a / (2 * m * nR * beta) = (a / 2) / (m * nR * beta) := by ring
      _ ≤ (a * (1 - E.finalFree)) / (m * nR * beta) :=
        div_le_div_of_nonneg_right hcle0 (by positivity)
  have hch0 : a * (1 - E.finalFree) ≤ a := by nlinarith [h1F_le, ha_pos]
  have hch : a * (1 - E.finalFree) / (m * nR * beta) ≤ a / (m * nR * beta) :=
    div_le_div_of_nonneg_right hch0 (by positivity)
  have hS0_nonneg : 0 ≤ S0 := by
    dsimp [S0]
    rw [WindowExperiment.squaredSkews]
    exact Finset.sum_nonneg (fun j hj => sq_nonneg _)
  have hT_nonneg : 0 ≤ T := by
    dsimp [T]
    exact Finset.sum_nonneg (fun j hj => by
      rw [WindowExperiment.squaredSkews]
      exact Finset.sum_nonneg (fun i hi => sq_nonneg _))
  have hTdiv_nonneg : 0 ≤ T / (2 * (K : ℝ)) := div_nonneg hT_nonneg (by positivity)
  have hpos_part_nonneg : 0 ≤ S0 / 2 + T / (2 * (K : ℝ)) := by
    nlinarith [hS0_nonneg, hTdiv_nonneg]
  have hmulB := mul_le_mul_of_nonneg_left hB_lower
    (show 0 ≤ a * (1 - E.finalFree) / (m * nR * beta) by positivity)
  have hcle_mul := mul_le_mul_of_nonneg_right hcle hpos_part_nonneg
  have hch_mul := mul_le_mul_of_nonneg_right hch (show 0 ≤ 2 * SK by
    dsimp [SK]
    rw [WindowExperiment.squaredSkews]
    positivity)
  have hS0part : S0 / (nR * m) ≤ (a / (2 * m * nR * beta)) * (S0 / 2) := by
    field_simp [ne_of_gt hn_pos, ne_of_gt hm_pos, ne_of_gt hbeta_pos]
    nlinarith [ha8, hS0_nonneg]
  have hTpart : a / (4 * nR * m * beta * K) * T =
      (a / (2 * m * nR * beta)) * (T / (2 * (K : ℝ))) := by
    field_simp [hKne, ne_of_gt hn_pos, ne_of_gt hm_pos, ne_of_gt hbeta_pos]
    ring
  have hprop18 : a * SK / (nR * m) ≤ 1 / (2 : ℝ) ^ K := by
    have hs := squaredSkews_le E hfit K le_rfl
    have hpowpos : 0 < (2 : ℝ) ^ K := by positivity
    change E.squaredSkews K ≤ m * nR / (a * (2 : ℝ) ^ K) at hs
    have hs_mul := mul_le_mul_of_nonneg_left hs (le_of_lt (mul_pos ha_pos hpowpos))
    field_simp [ne_of_gt ha_pos, ne_of_gt hpowpos] at hs_mul
    change a * SK / (nR * m) ≤ 1 / (2 : ℝ) ^ K
    field_simp [ne_of_gt hm_pos, ne_of_gt hn_pos, ne_of_gt hpowpos]
    nlinarith [hs_mul]
  have hsmall : 2 / (beta * (2 : ℝ) ^ K) ≤ (1 / 2 : ℝ) ^ K := by
    have hpowpos : 0 < (2 : ℝ) ^ K := by positivity
    have hbeta2 : (2 : ℝ) ≤ beta := by linarith
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    rw [inv_pow]
    field_simp [ne_of_gt hpowpos, ne_of_gt hbeta_pos]
    nlinarith [hbeta2, hpowpos]
  have hc_high_le : a / (m * nR * beta) * (2 * SK) ≤ (1 / 2 : ℝ) ^ K := by
    have hmul := mul_le_mul_of_nonneg_left hprop18 (show 0 ≤ 2 / beta by positivity)
    calc
      a / (m * nR * beta) * (2 * SK) = (2 / beta) * (a * SK / (nR * m)) := by
        field_simp [ne_of_gt hbeta_pos, ne_of_gt hm_pos, ne_of_gt hn_pos]
      _ ≤ (2 / beta) * (1 / (2 : ℝ) ^ K) := hmul
      _ = 2 / (beta * (2 : ℝ) ^ K) := by ring
      _ ≤ (1 / 2 : ℝ) ^ K := hsmall
  rw [hmean]
  rw [hTpart]
  calc
    (a / (2 * m * nR * beta)) * (T / (2 * (K : ℝ))) - (1 / 2 : ℝ) ^ K
        ≤ (a / (2 * m * nR * beta)) * (S0 / 2 + T / (2 * (K : ℝ))) -
            S0 / (nR * m) - (1 / 2 : ℝ) ^ K := by
          nlinarith [hS0part]
    _ ≤ (a * (1 - E.finalFree) / (m * nR * beta)) *
            (S0 / 2 + T / (2 * (K : ℝ))) - S0 / (nR * m) - (1 / 2 : ℝ) ^ K := by
          nlinarith [hcle_mul]
    _ ≤ (a * (1 - E.finalFree) / (m * nR * beta)) *
            (S0 / 2 + T / (2 * (K : ℝ))) - S0 / (nR * m) -
          (a / (m * nR * beta)) * (2 * SK) := by
          nlinarith [hc_high_le]
    _ ≤ (a * (1 - E.finalFree) / (m * nR * beta)) *
            (S0 / 2 + T / (2 * (K : ℝ))) - S0 / (nR * m) -
          (a * (1 - E.finalFree) / (m * nR * beta)) * (2 * SK) := by
          nlinarith [hch_mul]
    _ = (a * (1 - E.finalFree) / (m * nR * beta)) *
            (S0 / 2 + T / (2 * (K : ℝ)) - 2 * SK) - S0 / (nR * m) := by
          ring_nf
    _ ≤ (a * (1 - E.finalFree) / (m * nR * beta)) * B - S0 / (nR * m) := by
          nlinarith [hmulB]

end NearlyOptimalListLabeling.WindowExperiment

open NearlyOptimalListLabeling
open NearlyOptimalListLabeling.WindowExperiment

theorem solution (E : WindowExperiment) (hfit : E.Fits)
    (hne : 0 < E.directions.length) (hbeta : 1000 * E.maxScale ≤ E.beta)
    (halpha : 100 * E.beta ≤ E.effectiveAlpha) (hdense : E.initialFree ≤ 1 / 2) :
    E.moment (fun k v => E.drift k v ^ 2) ≤
      (100 * E.maxScale / E.beta) * E.moment (fun k v => E.drift k v) +
        (1 / 2 : ℝ) ^ E.maxScale := by
  classical
  let K : ℕ := E.maxScale
  let T : ℝ := ∑ j ∈ Finset.range (K + 1), E.squaredSkews j
  let A : ℝ := 8 * E.effectiveAlpha /
      ((E.capacity : ℝ) * (E.directions.length : ℝ) * E.beta ^ 2) * T
  have hKpos : 0 < K := hfit.2.2.1
  have hKposR : 0 < (K : ℝ) := by exact_mod_cast hKpos
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (Nat.succ_le_of_lt hKpos)
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKposR
  have hbetaK' : (1000 : ℝ) * K ≤ E.beta := by
    change (1000 : ℝ) * (E.maxScale : ℝ) ≤ E.beta at hbeta
    exact hbeta
  have hbeta_pos : 0 < E.beta := by nlinarith
  have hbeta600 : (600 : ℝ) ≤ E.beta := by nlinarith
  have hm_pos : 0 < (E.capacity : ℝ) := by exact_mod_cast hfit.1
  have hn_pos : 0 < (E.directions.length : ℝ) := by exact_mod_cast hne
  have h19 := lemma19 E hfit hne hbeta600 halpha
  dsimp at h19
  have hΛsq : E.moment (fun k v => E.normalizedDrift k.val v ^ 2) ≤ A := by
    simpa [A, T, K] using h19.2.1
  have hε : E.moment (fun k v => |E.driftError k.val v|) ≤ A := by
    simpa [A, T, K] using h19.2.2
  have hΛlow := moment_normalizedDrift_lower E hfit hne hbeta halpha hdense
  have hΛlow' : E.effectiveAlpha /
        (4 * (E.directions.length : ℝ) * (E.capacity : ℝ) * E.beta * K) * T -
        (1 / 2 : ℝ) ^ K ≤ E.moment (fun k v => E.normalizedDrift k.val v) := by
    simpa [T, K] using hΛlow
  have hcoef_eq : E.effectiveAlpha /
        (4 * (E.directions.length : ℝ) * (E.capacity : ℝ) * E.beta * K) * T =
      (E.beta / (32 * (K : ℝ))) * A := by
    simp [A, T]
    field_simp [hKne, ne_of_gt hbeta_pos, ne_of_gt hm_pos, ne_of_gt hn_pos]
    ring
  have hΛminus : E.moment (fun k v => E.normalizedDrift k.val v) - A ≤
      E.moment (fun k v => E.drift k.val v) := by
    calc
      E.moment (fun k v => E.normalizedDrift k.val v) - A ≤
          E.moment (fun k v => E.normalizedDrift k.val v) -
            E.moment (fun k v => |E.driftError k.val v|) := by
          nlinarith [hε]
      _ ≤ E.moment (fun k v => E.drift k.val v) :=
          moment_drift_lower E hfit hne
  have hEΔ_low : (E.beta / (32 * (K : ℝ)) - 1) * A - (1 / 2 : ℝ) ^ K ≤
      E.moment (fun k v => E.drift k.val v) := by
    calc
      (E.beta / (32 * (K : ℝ)) - 1) * A - (1 / 2 : ℝ) ^ K =
          (E.beta / (32 * (K : ℝ))) * A - A - (1 / 2 : ℝ) ^ K := by ring
      _ = E.effectiveAlpha /
            (4 * (E.directions.length : ℝ) * (E.capacity : ℝ) * E.beta * K) * T -
            A - (1 / 2 : ℝ) ^ K := by rw [hcoef_eq]
      _ ≤ E.moment (fun k v => E.normalizedDrift k.val v) - A := by
            nlinarith [hΛlow']
      _ ≤ E.moment (fun k v => E.drift k.val v) := hΛminus
  have hcoef_ge : (1 : ℝ) ≤ E.beta / (32 * (K : ℝ)) := by
    field_simp [hKne]
    nlinarith [hbetaK']
  have hcoef_nonneg : 0 ≤ E.beta / (32 * (K : ℝ)) - 1 := by linarith
  have hcoefΛsq := mul_le_mul_of_nonneg_left hΛsq hcoef_nonneg
  have hEΔsq : E.moment (fun k v => E.drift k.val v ^ 2) ≤
      2 * E.moment (fun k v => E.normalizedDrift k.val v ^ 2) :=
    moment_drift_sq_upper E hfit hne hbeta_pos hbeta
  have hcoef2 : E.beta / (100 * (K : ℝ)) ≤
      (E.beta / (32 * (K : ℝ)) - 1) / 2 := by
    field_simp [hKne]
    nlinarith [hbetaK']
  have hX_nonneg : 0 ≤ E.moment (fun k v => E.drift k.val v ^ 2) := by
    rw [WindowExperiment.moment]
    apply Finset.sum_nonneg
    intro k hk
    apply mul_nonneg (scaleMass_nonneg_local E.maxScale k)
    positivity
  have hhalf : E.moment (fun k v => E.drift k.val v ^ 2) / 2 ≤
      E.moment (fun k v => E.normalizedDrift k.val v ^ 2) := by
    nlinarith [hEΔsq]
  have hcoef_half := mul_le_mul_of_nonneg_left hhalf hcoef_nonneg
  have hlow : E.beta / (100 * (K : ℝ)) *
        E.moment (fun k v => E.drift k.val v ^ 2) - (1 / 2 : ℝ) ^ K ≤
      E.moment (fun k v => E.drift k.val v) := by
    calc
      E.beta / (100 * (K : ℝ)) *
            E.moment (fun k v => E.drift k.val v ^ 2) - (1 / 2 : ℝ) ^ K
          ≤ ((E.beta / (32 * (K : ℝ)) - 1) / 2) *
              E.moment (fun k v => E.drift k.val v ^ 2) - (1 / 2 : ℝ) ^ K := by
            nlinarith [mul_le_mul_of_nonneg_right hcoef2 hX_nonneg]
      _ = (E.beta / (32 * (K : ℝ)) - 1) *
            (E.moment (fun k v => E.drift k.val v ^ 2) / 2) - (1 / 2 : ℝ) ^ K := by ring
      _ ≤ (E.beta / (32 * (K : ℝ)) - 1) *
            E.moment (fun k v => E.normalizedDrift k.val v ^ 2) - (1 / 2 : ℝ) ^ K := by
            nlinarith [hcoef_half]
      _ ≤ E.moment (fun k v => E.drift k.val v) := by
            nlinarith [hEΔ_low, hcoefΛsq]
  have hratio : 100 * (K : ℝ) / E.beta ≤ 1 := by
    field_simp [ne_of_gt hbeta_pos]
    nlinarith [hbetaK']
  have hscale_nonneg : 0 ≤ 100 * (K : ℝ) / E.beta := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hlow hscale_nonneg
  calc
    E.moment (fun k v => E.drift k.val v ^ 2) =
        (100 * (K : ℝ) / E.beta) *
          (E.beta / (100 * (K : ℝ)) * E.moment (fun k v => E.drift k.val v ^ 2)) := by
        field_simp [hKne, ne_of_gt hbeta_pos]
    _ ≤ (100 * (K : ℝ) / E.beta) *
        (E.moment (fun k v => E.drift k.val v) + (1 / 2 : ℝ) ^ K) := by
        nlinarith [hscaled]
    _ = (100 * (K : ℝ) / E.beta) * E.moment (fun k v => E.drift k.val v) +
        (100 * (K : ℝ) / E.beta) * (1 / 2 : ℝ) ^ K := by ring
    _ ≤ (100 * (K : ℝ) / E.beta) * E.moment (fun k v => E.drift k.val v) +
        (1 / 2 : ℝ) ^ K := by
        have hmul := mul_le_mul_of_nonneg_left hratio (show 0 ≤ (1 / 2 : ℝ) ^ K by positivity)
        nlinarith
