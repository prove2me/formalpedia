-- Prove2me | solution 1 for BuenoPerez2026.beta_dandelion
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:27:21.855486+00:00
-- url     : https://prove2.me/submissions/8eddb80c-67ee-4b4f-9427-cff6180b588a

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib

open BuenoPerez2026 Matrix

namespace BuenoPerez2026

theorem keyF (k r a p b q : ℝ) (hk : 1 ≤ k) (hr : r^2 = k^2+1) (hr0 : 0 < r)
    (hS : k*a+p+k*b+q = 0) :
    0 ≤ k*(a-p)^2+k*(b-p)^2+k*(b-q)^2-(k+1-r)*(k*a^2+p^2+k*b^2+q^2) := by
  have hD : 0 < r*(r+1)*(k+r) := by positivity
  have h : r*(r+1)*(k+r) * ((k*(a-p)^2+k*(b-p)^2+k*(b-q)^2-(k+1-r)*(k*a^2+p^2+k*b^2+q^2))
      + (k*a+p+k*b+q)^2)
      = (r+1)*(k+r)*(a*k+p+q*r)^2 + k*r*(k+r)*(k*a+b*(r+1))^2 + k*(r+1)*(p*(k+r)-a)^2 := by
    linear_combination (a^2*k^2*r + a^2*k*r^2 + a^2*k*r + a^2*k + k*p^2*r + k*p^2 + p^2*r^2 + p^2*r) * hr
  rw [hS] at h
  have hk0 : 0 < k := by linarith
  have : 0 ≤ r*(r+1)*(k+r) * (k*(a-p)^2+k*(b-p)^2+k*(b-q)^2-(k+1-r)*(k*a^2+p^2+k*b^2+q^2)) := by
    nlinarith [h, mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ r+1) (by positivity : (0:ℝ) ≤ k+r)) (sq_nonneg (a*k+p+q*r)),
      mul_nonneg (by positivity : (0:ℝ) ≤ k*r*(k+r)) (sq_nonneg (k*a+b*(r+1))),
      mul_nonneg (by positivity : (0:ℝ) ≤ k*(r+1)) (sq_nonneg (p*(k+r)-a))]
  exact nonneg_of_mul_nonneg_right this hD

open scoped Classical

variable {n : ℕ}

theorem cell_sum (c : Fin n → Fin 4) (g : Fin 4 → ℝ) :
    ∑ i, g (c i) = ∑ s, ((Finset.univ.filter (fun i => c i = s)).card : ℝ) * g s := by
  rw [← Finset.sum_fiberwise' Finset.univ c g]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp

theorem fiber_sum (c : Fin n → Fin 4) (φ : Fin n → Fin 4 → ℝ) :
    ∑ i, φ i (c i) = ∑ s, ∑ i ∈ Finset.univ.filter (fun i => c i = s), φ i s := by
  rw [← Finset.sum_fiberwise Finset.univ c (fun i => φ i (c i))]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

theorem quad_eq (H : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    x ⬝ᵥ (H.lapMatrix ℝ *ᵥ x) = (∑ i, ∑ j, if H.Adj i j then (x i - x j)^2 else 0) / 2 := by
  rw [← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂']

theorem quad_nonneg (H : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (H.lapMatrix ℝ *ᵥ x) := by
  rw [quad_eq]; positivity

theorem sumsq_sub (s : Finset (Fin n)) (x : Fin n → ℝ) (m : ℝ) :
    ∑ i ∈ s, (x i - m)^2 = ∑ i ∈ s, (x i)^2 - 2 * m * ∑ i ∈ s, x i + (s.card : ℝ) * m^2 := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun i _ => by ring


theorem num_cell (H : SimpleGraph (Fin n)) (c : Fin n → Fin 4) (v : Fin 4 → ℝ)
    (P : Fin 4 → Fin 4 → Prop)
    (hP : ∀ i j, c i ≠ c j → (H.Adj i j ↔ P (c i) (c j))) :
    (fun i => v (c i)) ⬝ᵥ (H.lapMatrix ℝ *ᵥ (fun i => v (c i))) =
      (∑ s, ∑ t, ((Finset.univ.filter (fun i => c i = s)).card : ℝ) *
        ((Finset.univ.filter (fun i => c i = t)).card : ℝ) *
          (if P s t then (v s - v t)^2 else 0)) / 2 := by
  rw [quad_eq]
  congr 1
  have h1 : ∀ i j, (if H.Adj i j then (v (c i) - v (c j))^2 else (0:ℝ)) =
      (fun s t => if P s t then (v s - v t)^2 else (0:ℝ)) (c i) (c j) := by
    intro i j
    by_cases h : c i = c j
    · simp [h]
    · simp only [if_congr (hP i j h) rfl rfl]
  simp_rw [h1]
  rw [cell_sum c (fun s => ∑ j, (fun s t => if P s t then (v s - v t)^2 else (0:ℝ)) s (c j))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cell_sum c (fun t => (fun s t => if P s t then (v s - v t)^2 else (0:ℝ)) s t),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

theorem dand_n {k : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin 4} (hD : IsDandelion G k c) :
    (n : ℝ) = 2 * k + 2 := by
  obtain ⟨hk, h0, h1, h2, h3, hadj⟩ := hD
  have := cell_sum c (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  rw [this]
  simp [Fin.sum_univ_four, h0, h1, h2, h3]
  ring

example {k : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin 4} (hD : IsDandelion G k c) (v : Fin 4 → ℝ) :
    (fun i => v (c i)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (fun i => v (c i))) =
      (k * (v 0 - v 1)^2 + k * (v 1 - v 2)^2 + k * (v 2 - v 3)^2) := by
  obtain ⟨hk, h0, h1, h2, h3, hadj⟩ := hD
  rw [num_cell G c v (fun s t => ((s:ℕ)+1 = t ∨ (t:ℕ)+1 = s)) hadj]
  simp [Fin.sum_univ_four, h0, h1, h2, h3]
  ring


theorem dot_pos (x : Fin n → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have h0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  refine lt_of_le_of_ne h0 fun h => hx ?_
  exact dotProduct_self_eq_zero.1 h.symm

theorem algConn_le (H : SimpleGraph (Fin n)) (x : Fin n → ℝ) (hx0 : x ≠ 0)
    (hsum : ∑ i, x i = 0) :
    algConn H ≤ (x ⬝ᵥ (H.lapMatrix ℝ *ᵥ x)) / (x ⬝ᵥ x) := by
  unfold algConn
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨y, ⟨hy0, _⟩, rfl⟩
    exact div_nonneg (quad_nonneg H y) (dot_pos y hy0).le
  · exact ⟨x, ⟨hx0, hsum⟩, rfl⟩

theorem le_algConn (H : SimpleGraph (Fin n)) (t : ℝ) (x : Fin n → ℝ) (hx0 : x ≠ 0)
    (hsum : ∑ i, x i = 0)
    (h : ∀ y : Fin n → ℝ, y ≠ 0 → ∑ i, y i = 0 → t * (y ⬝ᵥ y) ≤ y ⬝ᵥ (H.lapMatrix ℝ *ᵥ y)) :
    t ≤ algConn H := by
  unfold algConn
  apply le_csInf
  · exact ⟨_, ⟨x, ⟨hx0, hsum⟩, rfl⟩⟩
  · rintro _ ⟨y, ⟨hy0, hys⟩, rfl⟩
    rw [le_div_iff₀ (dot_pos y hy0)]
    exact h y hy0 hys


theorem tau_eq {k : ℕ} (hn : (n : ℝ) = 2 * k + 2) :
    tau n = k + 1 - Real.sqrt ((k:ℝ)^2 + 1) := by
  unfold tau
  have h : Real.sqrt (((n:ℝ) - 2)^2 + 4) = 2 * Real.sqrt ((k:ℝ)^2 + 1) := by
    rw [hn]
    have : ((2 * (k:ℝ) + 2 - 2)^2 + 4) = (2 * Real.sqrt ((k:ℝ)^2 + 1))^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [this, Real.sqrt_sq (by positivity)]
  rw [h, hn]; ring

theorem dand_ne {k : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin 4} (hD : IsDandelion G k c)
    (w : Fin 4 → ℝ) (hw : w 0 ≠ 0) : (fun i => w (c i)) ≠ 0 := by
  obtain ⟨hk, h0, -⟩ := hD
  have : 0 < (Finset.univ.filter (fun i => c i = 0)).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 this
  intro h
  have := congrFun h i
  simp only [Finset.mem_filter] at hi
  simp [hi.2] at this
  exact hw this

theorem upper_G {k : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin 4} (hD : IsDandelion G k c) :
    algConn G ≤ tau n := by
  have hn := dand_n hD
  rw [tau_eq hn]
  set r := Real.sqrt ((k:ℝ)^2 + 1) with hrdef
  have hr : r^2 = (k:ℝ)^2 + 1 := Real.sq_sqrt (by positivity)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast hD.1
  set w : Fin 4 → ℝ := ![(k:ℝ), k*(r-k), 1-r, -k] with hw
  have hne := dand_ne hD w (by simp [hw]; have := hD.1; omega)
  obtain ⟨hk1, h0, h1, h2, h3, hadj⟩ := hD
  have hsum : ∑ i, (fun i => w (c i)) i = 0 := by
    simp only []
    rw [cell_sum c w]
    simp [Fin.sum_univ_four, h0, h1, h2, h3, hw]
    ring
  have hden : (fun i => w (c i)) ⬝ᵥ (fun i => w (c i)) =
      k * (k:ℝ)^2 + (k*(r-k))^2 + k * (1-r)^2 + (-(k:ℝ))^2 := by
    have := cell_sum c (fun s => w s * w s)
    simp only [dotProduct]
    rw [this]
    simp [Fin.sum_univ_four, h0, h1, h2, h3, hw]
    ring
  have hnum := num_cell G c w (fun s t => ((s:ℕ)+1 = t ∨ (t:ℕ)+1 = s)) hadj
  have hnum2 : (fun i => w (c i)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (fun i => w (c i))) =
      (k:ℝ) * (k - k*(r-k))^2 + k * (k*(r-k) - (1-r))^2 + k * ((1-r) - (-(k:ℝ)))^2 := by
    rw [hnum]
    simp [Fin.sum_univ_four, h0, h1, h2, h3, hw]
    ring
  refine (algConn_le G _ hne hsum).trans ?_
  rw [hden, hnum2, div_le_iff₀ (by rw [← hden]; exact dot_pos _ hne)]
  nlinarith [hr]


theorem upper_Gc {k : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin 4} (hD : IsDandelion G k c) :
    algConn Gᶜ ≤ tau n := by
  have hn := dand_n hD
  rw [tau_eq hn]
  set r := Real.sqrt ((k:ℝ)^2 + 1) with hrdef
  have hr : r^2 = (k:ℝ)^2 + 1 := Real.sq_sqrt (by positivity)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast hD.1
  set w : Fin 4 → ℝ := ![(k:ℝ), -(k*(r+k)), 1+r, -k] with hw
  have hne := dand_ne hD w (by simp [hw]; have := hD.1; omega)
  obtain ⟨hk1, h0, h1, h2, h3, hadj⟩ := hD
  have hsum : ∑ i, (fun i => w (c i)) i = 0 := by
    simp only []
    rw [cell_sum c w]
    simp [Fin.sum_univ_four, h0, h1, h2, h3, hw]
    ring
  have hden : (fun i => w (c i)) ⬝ᵥ (fun i => w (c i)) =
      k * (k:ℝ)^2 + (k*(r+k))^2 + k * (1+r)^2 + (-(k:ℝ))^2 := by
    have := cell_sum c (fun s => w s * w s)
    simp only [dotProduct]
    rw [this]
    simp [Fin.sum_univ_four, h0, h1, h2, h3, hw]
    ring
  have hP : ∀ i j, c i ≠ c j → (Gᶜ.Adj i j ↔
      (fun s t : Fin 4 => ¬ ((s:ℕ)+1 = t ∨ (t:ℕ)+1 = s)) (c i) (c j)) := by
    intro i j h
    have hij : i ≠ j := fun e => h (by rw [e])
    simp only [SimpleGraph.compl_adj, hij, ne_eq, not_false_eq_true, true_and]
    rw [hadj i j h]
  let _ : DecidableRel Gᶜ.Adj := fun a b => Classical.propDecidable _
  have hnum := num_cell Gᶜ c w (fun s t => ¬ ((s:ℕ)+1 = t ∨ (t:ℕ)+1 = s)) hP
  have hnum2 : (fun i => w (c i)) ⬝ᵥ (Gᶜ.lapMatrix ℝ *ᵥ (fun i => w (c i))) =
      (k:ℝ)^2 * (k - (1+r))^2 + k * (k - (-(k:ℝ)))^2 + (-(k*(r+k)) - (-(k:ℝ)))^2 := by
    rw [hnum]
    simp [Fin.sum_univ_four, h0, h1, h2, h3, hw]
    ring
  refine (algConn_le Gᶜ _ hne hsum).trans ?_
  rw [hden, hnum2, div_le_iff₀ (by rw [← hden]; exact dot_pos _ hne)]
  nlinarith [hr]


theorem final_ineq (k r SA p SB q QA QB : ℝ) (hk : 1 ≤ k) (hr : r^2 = k^2+1) (hr0 : 0 < r)
    (hS : SA + p + SB + q = 0) (hA : SA^2 ≤ k * QA) (hB : SB^2 ≤ k * QB) :
    (k+1-r) * (QA + p^2 + QB + q^2) ≤
      (QA - 2*p*SA + k*p^2) + (QB - 2*p*SB + k*p^2) + (QB - 2*q*SB + k*q^2) := by
  have hk0 : 0 < k := by linarith
  set a := SA / k with ha
  set b := SB / k with hb
  have hSA : SA = k * a := by rw [ha]; field_simp
  have hSB : SB = k * b := by rw [hb]; field_simp
  have hF := keyF k r a p b q hk hr hr0 (by rw [hSA, hSB] at hS; linarith)
  have hQA : k * a^2 ≤ QA := by
    have : k * (k * a^2) ≤ k * QA := by rw [hSA] at hA; nlinarith
    exact le_of_mul_le_mul_left this hk0
  have hQB : k * b^2 ≤ QB := by
    have : k * (k * b^2) ≤ k * QB := by rw [hSB] at hB; nlinarith
    exact le_of_mul_le_mul_left this hk0
  have hr1 : r ≤ k + 1 := by nlinarith
  have hr2 : k ≤ r := by nlinarith
  have h1 : 0 ≤ (1 - (k+1-r)) * (QA - k*a^2) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (2 - (k+1-r)) * (QB - k*b^2) := mul_nonneg (by linarith) (by linarith)
  rw [hSA, hSB]
  nlinarith [hF, h1, h2]

theorem lower_G {k : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin 4} (hD : IsDandelion G k c)
    (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    tau n * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  have hn := dand_n hD
  rw [tau_eq hn, quad_eq]
  set r := Real.sqrt ((k:ℝ)^2 + 1) with hrdef
  have hr : r^2 = (k:ℝ)^2 + 1 := Real.sq_sqrt (by positivity)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast hD.1
  obtain ⟨hk1, h0, h1, h2, h3, hadj⟩ := hD
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h3
  set A := Finset.univ.filter (fun i => c i = 0) with hA
  set B := Finset.univ.filter (fun i => c i = 2) with hB
  -- the sum of squares and sum
  have hden : x ⬝ᵥ x = ∑ i ∈ A, (x i)^2 + (x p)^2 + ∑ i ∈ B, (x i)^2 + (x q)^2 := by
    have := fiber_sum c (fun i _ => x i * x i)
    simp only [dotProduct]
    rw [this]
    simp [Fin.sum_univ_four, hp, hq, ← hA, ← hB, sq]
  have hsum : ∑ i ∈ A, x i + x p + ∑ i ∈ B, x i + x q = 0 := by
    have := fiber_sum c (fun i _ => x i)
    rw [← hx, this]
    simp [Fin.sum_univ_four, hp, hq, ← hA, ← hB]
  have hT : (∑ i, ∑ j, if (((c i : Fin 4) : ℕ) + 1 = (c j : ℕ) ∨ ((c j : Fin 4) : ℕ) + 1 = (c i : ℕ))
      then (x i - x j)^2 else 0) =
      2 * (∑ i ∈ A, (x i - x p)^2 + ∑ i ∈ B, (x i - x p)^2 + ∑ i ∈ B, (x i - x q)^2) := by
    rw [fiber_sum c (fun i s => ∑ j, if ((s : ℕ) + 1 = (c j : ℕ) ∨ ((c j : Fin 4) : ℕ) + 1 = (s : ℕ))
      then (x i - x j)^2 else 0)]
    have e : ∀ (s : Fin 4) (i : Fin n), (∑ j, if ((s : ℕ) + 1 = (c j : ℕ) ∨ ((c j : Fin 4) : ℕ) + 1 = (s : ℕ))
      then (x i - x j)^2 else 0) = ∑ t, ∑ j ∈ Finset.univ.filter (fun j => c j = t),
        (if ((s : ℕ) + 1 = (t : ℕ) ∨ (t : ℕ) + 1 = (s : ℕ)) then (x i - x j)^2 else 0) := by
      intro s i
      exact fiber_sum c (fun j t => if ((s : ℕ) + 1 = (t : ℕ) ∨ (t : ℕ) + 1 = (s : ℕ)) then (x i - x j)^2 else 0)
    simp only [e]
    simp [Fin.sum_univ_four, hp, hq, ← hA, ← hB]
    have sw : ∀ (S : Finset (Fin n)) (m : Fin n), ∑ i ∈ S, (x m - x i)^2 = ∑ i ∈ S, (x i - x m)^2 :=
      fun S m => Finset.sum_congr rfl fun i _ => by ring
    rw [sw A p, sw B p, sw B q, Finset.sum_add_distrib]
    ring
  -- lower bound by cross-cell edges
  have hle : (∑ i, ∑ j, if (((c i : Fin 4) : ℕ) + 1 = (c j : ℕ) ∨ ((c j : Fin 4) : ℕ) + 1 = (c i : ℕ))
      then (x i - x j)^2 else 0) ≤ ∑ i, ∑ j, if G.Adj i j then (x i - x j)^2 else 0 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h : ((c i : Fin 4) : ℕ) + 1 = (c j : ℕ) ∨ ((c j : Fin 4) : ℕ) + 1 = (c i : ℕ)
    · have hne : c i ≠ c j := by
        intro e; rw [e] at h; omega
      rw [if_pos h, if_pos ((hadj i j hne).2 h)]
    · rw [if_neg h]
      split_ifs <;> positivity
  have hcardA : (A.card : ℝ) = k := by rw [hA, h0]
  have hcardB : (B.card : ℝ) = k := by rw [hB, h2]
  have hSA : (∑ i ∈ A, x i)^2 ≤ k * ∑ i ∈ A, (x i)^2 := by
    have := sq_sum_le_card_mul_sum_sq (s := A) (f := x)
    rwa [hcardA] at this
  have hSB : (∑ i ∈ B, x i)^2 ≤ k * ∑ i ∈ B, (x i)^2 := by
    have := sq_sum_le_card_mul_sum_sq (s := B) (f := x)
    rwa [hcardB] at this
  have hfin := final_ineq k r _ (x p) _ (x q) _ _ hk hr hr0 hsum hSA hSB
  rw [hden]
  rw [sumsq_sub A x (x p), sumsq_sub B x (x p), sumsq_sub B x (x q), hcardA, hcardB] at hT
  have hle2 := hle
  rw [hT] at hle2
  linarith


theorem exists_x {k : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin 4} (hD : IsDandelion G k c) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∑ i, x i = 0 := by
  have hr0 : 0 < Real.sqrt ((k:ℝ)^2 + 1) := Real.sqrt_pos.2 (by positivity)
  set r := Real.sqrt ((k:ℝ)^2 + 1) with hrdef
  set w : Fin 4 → ℝ := ![(k:ℝ), k*(r-k), 1-r, -k] with hw
  have hne := dand_ne hD w (by simp [hw]; have := hD.1; omega)
  obtain ⟨hk1, h0, h1, h2, h3, hadj⟩ := hD
  refine ⟨fun i => w (c i), hne, ?_⟩
  simp only []
  rw [cell_sum c w]
  simp [Fin.sum_univ_four, h0, h1, h2, h3, hw]
  ring

end BuenoPerez2026

open BuenoPerez2026 in
theorem solution {n k : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin 4}
    (hD : IsDandelion G k c) : beta G = tau n := by
  obtain ⟨x, hx0, hxs⟩ := exists_x hD
  have hup := upper_G hD
  have hup' := upper_Gc hD
  have hlow : tau n ≤ algConn G := le_algConn G (tau n) x hx0 hxs (fun y _ hy => lower_G hD y hy)
  unfold beta
  exact le_antisymm (max_le hup hup') (hlow.trans (le_max_left _ _))
