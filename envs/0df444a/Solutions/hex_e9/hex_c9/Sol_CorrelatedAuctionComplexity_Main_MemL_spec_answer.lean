-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.MemL.spec_answer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:51:03.179565+00:00
-- url     : https://prove2.me/submissions/9567799a-d781-4cb5-8a28-a7c7b930341c

import Theorems.hex_a6.hex_db.Thm_CorrelatedAuctionComplexity_Main_MemL_decode_bridge
import Theorems.hex_12.hex_5d.Thm_CorrelatedAuctionComplexity_Main_MemL_uQ_eq
import Theorems.hex_32.hex_97.Thm_CorrelatedAuctionComplexity_Main_MemL_pure_lip
import Theorems.hex_af.hex_8f.Thm_CorrelatedAuctionComplexity_Main_MemL_pure_bounds
import Theorems.hex_26.hex_de.Thm_CorrelatedAuctionComplexity_Main_MemL_decode_profile
import Theorems.hex_b3.hex_c8.Thm_CorrelatedAuctionComplexity_Main_MemL_ey_single
import Theorems.hex_70.hex_8a.Thm_CorrelatedAuctionComplexity_Main_MemL_witness_len
set_option autoImplicit false
namespace SpecAux
open Finset
theorem getD_map_range {α : Type} (N : ℕ) (F : ℕ → α) (d : α) (x : ℕ) :
    ((List.range N).map F).getD x d = if x < N then F x else d := by
  by_cases h : x < N
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [if_neg h, List.getD_eq_default]; simpa using h
theorem lsum_range (K : ℕ) (g : ℕ → ℚ) :
    ((List.range K).map g).sum = ∑ a ∈ Finset.range K, g a := by
  induction K with
  | zero => simp
  | succ K ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem lsum_filter {α : Type} (l : List α) (p : α → Bool) (g : α → ℚ) :
    ((l.filter p).map g).sum = (l.map fun a => if p a then g a else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [List.filter_cons, h, ih]
theorem quot_lip (N N' D D' m : ℚ) (hm : 0 < m) (hD : m ≤ D) (hD' : 0 < D') (hN' : 0 ≤ N')
    (hND : N' ≤ D') : |N / D - N' / D'| ≤ (|N - N'| + |D - D'|) / m := by
  have hDpos : 0 < D := lt_of_lt_of_le hm hD
  have key : N / D - N' / D' = ((N - N') + (N' / D') * (D' - D)) / D := by
    field_simp; ring
  have hq0 : 0 ≤ N' / D' := div_nonneg hN' hD'.le
  have hq1 : N' / D' ≤ 1 := (div_le_one hD').2 hND
  rw [key, abs_div, abs_of_pos hDpos]
  have h1 : |(N - N') + (N' / D') * (D' - D)| ≤ |N - N'| + |D - D'| := by
    calc |(N - N') + (N' / D') * (D' - D)| ≤ |N - N'| + |(N' / D') * (D' - D)| := abs_add_le _ _
      _ = |N - N'| + (N' / D') * |D - D'| := by rw [abs_mul, abs_of_nonneg hq0, abs_sub_comm D' D]
      _ ≤ |N - N'| + 1 * |D - D'| := by gcongr
      _ = |N - N'| + |D - D'| := by ring
  calc |(N - N') + (N' / D') * (D' - D)| / D ≤ (|N - N'| + |D - D'|) / D := by gcongr
    _ ≤ (|N - N'| + |D - D'|) / m := by
        apply div_le_div_of_nonneg_left (by positivity) hm hD
section Block
variable (K : ℕ) (P : ℕ → Prop) [DecidablePred P]
def utB (s u : ℕ → ℚ) : ℚ := ∑ a ∈ range K, s a * u a
def phB (s u : ℕ → ℚ) (a : ℕ) : ℚ := max 0 (u a - utB K s u)
def denB (s u : ℕ → ℚ) : ℚ := 1 + ∑ a ∈ range K, if P a then phB K s u a else 0
def nashB (s u : ℕ → ℚ) (x : ℕ) : ℚ := (s x + phB K s u x) / denB K P s u
theorem phB_nonneg (s u : ℕ → ℚ) (a : ℕ) : 0 ≤ phB K s u a := le_max_left _ _
theorem denB_ge_one (s u : ℕ → ℚ) : 1 ≤ denB K P s u := by
  unfold denB
  have : 0 ≤ ∑ a ∈ range K, if P a then phB K s u a else 0 :=
    Finset.sum_nonneg fun a _ => by split_ifs <;> simp [phB_nonneg]
  linarith
theorem phB_le_sum (s u : ℕ → ℚ) (x : ℕ) (hx : x < K) (hP : P x) :
    phB K s u x ≤ ∑ a ∈ range K, if P a then phB K s u a else 0 := by
  have := Finset.single_le_sum (f := fun a => if P a then phB K s u a else 0)
    (fun a _ => by split_ifs <;> simp [phB_nonneg]) (Finset.mem_range.2 hx)
  simpa [hP] using this
theorem s_le_one (s : ℕ → ℚ) (hs0 : ∀ a < K, 0 ≤ s a) (hs1 : ∑ a ∈ range K, s a = 1)
    (x : ℕ) (hx : x < K) : s x ≤ 1 := by
  have := Finset.single_le_sum (f := s) (fun a ha => hs0 a (Finset.mem_range.1 ha))
    (Finset.mem_range.2 hx)
  linarith
theorem nashB_num_le (s u : ℕ → ℚ) (x : ℕ) (hx : x < K) (hP : P x) (hsx : s x ≤ 1) :
    s x + phB K s u x ≤ denB K P s u := by
  unfold denB; have := phB_le_sum K P s u x hx hP; linarith
theorem nashB_mem (s u : ℕ → ℚ) (x : ℕ) (hx : x < K) (hP : P x) (hs0 : 0 ≤ s x) (hsx : s x ≤ 1) :
    0 ≤ nashB K P s u x ∧ nashB K P s u x ≤ 1 := by
  have hD := denB_ge_one K P s u
  have hN := nashB_num_le K P s u x hx hP hsx
  unfold nashB
  constructor
  · exact div_nonneg (by have := phB_nonneg K s u x; linarith) (by linarith)
  · exact (div_le_one (by linarith)).2 hN
theorem utB_lip (s s' u u' : ℕ → ℚ) (ξ lam : ℚ) (hξ : 0 ≤ ξ) (hl : 0 ≤ lam)
    (hoff : ∀ a < K, ¬ P a → s a = 0 ∧ s' a = 0) (hs'0 : ∀ a < K, 0 ≤ s' a)
    (hs'1 : ∑ a ∈ range K, s' a = 1) (hsd : ∀ a < K, |s a - s' a| ≤ ξ)
    (hu1 : ∀ a < K, P a → |u a| ≤ 1) (hud : ∀ a < K, P a → |u a - u' a| ≤ lam) :
    |utB K s u - utB K s' u'| ≤ K * ξ + lam := by
  unfold utB
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ a ∈ range K, |s a * u a - s' a * u' a| ≤ ξ + s' a * lam := by
    intro a ha
    have ha := Finset.mem_range.1 ha
    by_cases hP : P a
    · have e : s a * u a - s' a * u' a = (s a - s' a) * u a + s' a * (u a - u' a) := by ring
      rw [e]
      calc |(s a - s' a) * u a + s' a * (u a - u' a)|
          ≤ |(s a - s' a) * u a| + |s' a * (u a - u' a)| := abs_add_le _ _
        _ = |s a - s' a| * |u a| + s' a * |u a - u' a| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hs'0 a ha)]
        _ ≤ ξ * 1 + s' a * lam := by
            exact add_le_add (mul_le_mul (hsd a ha) (hu1 a ha hP) (abs_nonneg _) hξ)
              (mul_le_mul_of_nonneg_left (hud a ha hP) (hs'0 a ha))
        _ = ξ + s' a * lam := by ring
    · obtain ⟨h1, h2⟩ := hoff a ha hP
      rw [h1, h2]; simpa using hξ
  calc |∑ a ∈ range K, (s a * u a - s' a * u' a)| ≤ ∑ a ∈ range K, |s a * u a - s' a * u' a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ range K, (ξ + s' a * lam) := Finset.sum_le_sum hterm
    _ = K * ξ + lam := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs'1]; simp
theorem nashB_lip (s s' u u' : ℕ → ℚ) (ξ lam : ℚ) (hξ : 0 ≤ ξ) (hl : 0 ≤ lam)
    (hoff : ∀ a < K, ¬ P a → s a = 0 ∧ s' a = 0) (hs'0 : ∀ a < K, 0 ≤ s' a)
    (hs'1 : ∑ a ∈ range K, s' a = 1) (hsd : ∀ a < K, |s a - s' a| ≤ ξ)
    (hu1 : ∀ a < K, P a → |u a| ≤ 1) (hud : ∀ a < K, P a → |u a - u' a| ≤ lam)
    (x : ℕ) (hx : x < K) (hP : P x) :
    |nashB K P s u x - nashB K P s' u' x| ≤ ξ + (1 + K) * (2 * lam + K * ξ) := by
  have hut := utB_lip K P s s' u u' ξ lam hξ hl hoff hs'0 hs'1 hsd hu1 hud
  have hph : ∀ a < K, P a → |phB K s u a - phB K s' u' a| ≤ 2 * lam + K * ξ := by
    intro a ha hPa
    unfold phB
    calc |max 0 (u a - utB K s u) - max 0 (u' a - utB K s' u')|
        ≤ |(u a - utB K s u) - (u' a - utB K s' u')| := by
          rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
      _ = |(u a - u' a) - (utB K s u - utB K s' u')| := by congr 1; ring
      _ ≤ |u a - u' a| + |utB K s u - utB K s' u'| := abs_sub _ _
      _ ≤ lam + (K * ξ + lam) := add_le_add (hud a ha hPa) hut
      _ = 2 * lam + K * ξ := by ring
  have hden : |denB K P s u - denB K P s' u'| ≤ K * (2 * lam + K * ξ) := by
    unfold denB
    have e : (1 + ∑ a ∈ range K, if P a then phB K s u a else 0) -
        (1 + ∑ a ∈ range K, if P a then phB K s' u' a else 0) =
        ∑ a ∈ range K, ((if P a then phB K s u a else 0) - if P a then phB K s' u' a else 0) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [e]
    calc _ ≤ ∑ a ∈ range K, |(if P a then phB K s u a else 0) - if P a then phB K s' u' a else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ range K, (2 * lam + K * ξ) := by
          apply Finset.sum_le_sum
          intro a ha
          have ha := Finset.mem_range.1 ha
          split_ifs with hPa
          · exact hph a ha hPa
          · simp; positivity
      _ = K * (2 * lam + K * ξ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hs'x1 := s_le_one K s' hs'0 hs'1 x hx
  have hnum : |(s x + phB K s u x) - (s' x + phB K s' u' x)| ≤ ξ + (2 * lam + K * ξ) := by
    calc _ = |(s x - s' x) + (phB K s u x - phB K s' u' x)| := by congr 1; ring
      _ ≤ |s x - s' x| + |phB K s u x - phB K s' u' x| := abs_add_le _ _
      _ ≤ _ := add_le_add (hsd x hx) (hph x hx hP)
  unfold nashB
  have hq := quot_lip (s x + phB K s u x) (s' x + phB K s' u' x) (denB K P s u) (denB K P s' u') 1
    one_pos (denB_ge_one K P s u) (by linarith [denB_ge_one K P s' u'])
    (by have := phB_nonneg K s' u' x; linarith [hs'0 x hx])
    (nashB_num_le K P s' u' x hx hP hs'x1)
  rw [div_one] at hq
  calc _ ≤ _ := hq
    _ ≤ ξ + (2 * lam + K * ξ) + K * (2 * lam + K * ξ) := add_le_add hnum hden
    _ = ξ + (1 + K) * (2 * lam + K * ξ) := by ring
theorem nashB_sum (s u : ℕ → ℚ) (hoff : ∀ a < K, ¬ P a → s a = 0)
    (hs1 : ∑ a ∈ range K, s a = 1) :
    ∑ a ∈ range K, (if P a then nashB K P s u a else 0) = 1 := by
  have hD := denB_ge_one K P s u
  have e : ∀ a ∈ range K, (if P a then nashB K P s u a else 0) =
      ((s a + if P a then phB K s u a else 0)) / denB K P s u := by
    intro a ha
    unfold nashB
    split_ifs with hPa
    · rfl
    · rw [hoff a (Finset.mem_range.1 ha) hPa]; simp
  rw [Finset.sum_congr rfl e, ← Finset.sum_div, Finset.sum_add_distrib, hs1]
  unfold denB
  exact div_self (by unfold denB at hD; linarith)
end Block
section Rho
variable (K : ℕ) (P : ℕ → Prop) [DecidablePred P]
def ZB (z : ℕ → ℚ) : ℚ := ∑ a ∈ range K, if P a then z a else 0
def kB : ℚ := ∑ a ∈ range K, if P a then (1 : ℚ) else 0
def rhoB (h : ℚ) (z : ℕ → ℚ) (x : ℕ) : ℚ := (z x + h) / (ZB K P z + h * kB K P)
theorem kB_ge_one (a0 : ℕ) (ha0 : a0 < K) (hP0 : P a0) : 1 ≤ kB K P := by
  have := Finset.single_le_sum (f := fun a => if P a then (1 : ℚ) else 0)
    (fun a _ => by split_ifs <;> norm_num) (Finset.mem_range.2 ha0)
  simpa [kB, hP0] using this
theorem kB_le (P : ℕ → Prop) [DecidablePred P] : kB K P ≤ K := by
  unfold kB
  calc _ ≤ ∑ a ∈ range K, (1 : ℚ) := Finset.sum_le_sum fun a _ => by split_ifs <;> norm_num
    _ = K := by simp
theorem ZB_nonneg (z : ℕ → ℚ) (hz : ∀ a < K, P a → 0 ≤ z a) : 0 ≤ ZB K P z :=
  Finset.sum_nonneg fun a ha => by split_ifs with h; exact hz a (Finset.mem_range.1 ha) h; rfl
theorem z_le_ZB (z : ℕ → ℚ) (hz : ∀ a < K, P a → 0 ≤ z a) (x : ℕ) (hx : x < K) (hP : P x) :
    z x ≤ ZB K P z := by
  have := Finset.single_le_sum (f := fun a => if P a then z a else 0)
    (fun a ha => by split_ifs with h; exact hz a (Finset.mem_range.1 ha) h; rfl)
    (Finset.mem_range.2 hx)
  simpa [hP, ZB] using this
theorem rhoB_den_ge (h : ℚ) (hh : 0 < h) (z : ℕ → ℚ) (hz : ∀ a < K, P a → 0 ≤ z a)
    (a0 : ℕ) (ha0 : a0 < K) (hP0 : P a0) : h ≤ ZB K P z + h * kB K P := by
  have := ZB_nonneg K P z hz
  have := kB_ge_one K P a0 ha0 hP0
  nlinarith
theorem rhoB_mem (h : ℚ) (hh : 0 < h) (z : ℕ → ℚ) (hz : ∀ a < K, P a → 0 ≤ z a)
    (a0 : ℕ) (ha0 : a0 < K) (hP0 : P a0) (x : ℕ) (hx : x < K) (hP : P x) :
    0 ≤ rhoB K P h z x ∧ rhoB K P h z x ≤ 1 := by
  have hD := rhoB_den_ge K P h hh z hz a0 ha0 hP0
  have := z_le_ZB K P z hz x hx hP
  have := kB_ge_one K P a0 ha0 hP0
  unfold rhoB
  constructor
  · exact div_nonneg (by linarith [hz x hx hP]) (by linarith)
  · rw [div_le_one (by linarith)]; nlinarith
theorem rhoB_sum (h : ℚ) (hh : 0 < h) (z : ℕ → ℚ) (hz : ∀ a < K, P a → 0 ≤ z a)
    (a0 : ℕ) (ha0 : a0 < K) (hP0 : P a0) :
    ∑ a ∈ range K, (if P a then rhoB K P h z a else 0) = 1 := by
  have hD := rhoB_den_ge K P h hh z hz a0 ha0 hP0
  have e : ∀ a ∈ range K, (if P a then rhoB K P h z a else 0) =
      ((if P a then z a else 0) + h * (if P a then (1 : ℚ) else 0)) / (ZB K P z + h * kB K P) := by
    intro a _
    unfold rhoB; split_ifs <;> simp
  have hD0 : ZB K P z + h * kB K P ≠ 0 := by linarith
  rw [Finset.sum_congr rfl e, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact div_self hD0
theorem rhoB_lip (h : ℚ) (hh : 0 < h) (z z' : ℕ → ℚ) (hz : ∀ a < K, P a → 0 ≤ z a)
    (hz' : ∀ a < K, P a → 0 ≤ z' a) (d : ℚ) (hd : 0 ≤ d) (hzd : ∀ a < K, P a → |z a - z' a| ≤ d)
    (a0 : ℕ) (ha0 : a0 < K) (hP0 : P a0) (x : ℕ) (hx : x < K) (hP : P x) :
    |rhoB K P h z x - rhoB K P h z' x| ≤ (1 + K) * d / h := by
  have hD := rhoB_den_ge K P h hh z hz a0 ha0 hP0
  have hD' := rhoB_den_ge K P h hh z' hz' a0 ha0 hP0
  have hk1 := kB_ge_one K P a0 ha0 hP0
  have hZ' := z_le_ZB K P z' hz' x hx hP
  have hq := quot_lip (z x + h) (z' x + h) (ZB K P z + h * kB K P) (ZB K P z' + h * kB K P) h hh hD
    (by linarith) (by linarith [hz' x hx hP]) (by nlinarith)
  have hZd : |ZB K P z - ZB K P z'| ≤ K * d := by
    unfold ZB
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ a ∈ range K, |(if P a then z a else 0) - if P a then z' a else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ range K, d := Finset.sum_le_sum fun a ha => by
          split_ifs with hPa
          · exact hzd a (Finset.mem_range.1 ha) hPa
          · simpa using hd
      _ = K * d := by simp
  unfold rhoB
  calc _ ≤ _ := hq
    _ ≤ (d + K * d) / h := by
        apply div_le_div_of_nonneg_right _ hh.le
        calc |z x + h - (z' x + h)| + |ZB K P z + h * kB K P - (ZB K P z' + h * kB K P)|
            = |z x - z' x| + |ZB K P z - ZB K P z'| := by congr 2 <;> ring
          _ ≤ d + K * d := add_le_add (hzd x hx hP) hZd
    _ = (1 + K) * d / h := by ring
theorem rhoB_close (h η : ℚ) (hh : 0 < h) (hη0 : 0 ≤ η) (hη : η < h) (hKh : (K : ℚ) * h ≤ 1 / 4)
    (z : ℕ → ℚ) (hz : ∀ a < K, P a → 0 ≤ z a ∧ z a ≤ 1) (hZ : |ZB K P z - 1| ≤ kB K P * η)
    (a0 : ℕ) (ha0 : a0 < K) (hP0 : P a0) (x : ℕ) (hx : x < K) (hP : P x) :
    |rhoB K P h z x - z x| ≤ 4 * K * h := by
  have hk1 := kB_ge_one K P a0 ha0 hP0
  have hkK := kB_le K P
  set k := kB K P
  set Z := ZB K P z
  have hzx := hz x hx hP
  have hkη : k * η ≤ k * h := by nlinarith
  have hkh : k * h ≤ K * h := by nlinarith
  have hZlo : 1 / 2 ≤ Z := by
    have := (abs_le.1 hZ).1; nlinarith
  have hD : 1 / 2 ≤ Z + h * k := by nlinarith
  have e : rhoB K P h z x - z x = (z x * (1 - Z) + h * (1 - k * z x)) / (Z + h * k) := by
    have hDne : Z + h * k ≠ 0 := by linarith
    show (z x + h) / (Z + h * k) - z x = _
    field_simp; ring
  rw [e, abs_div, abs_of_pos (show (0:ℚ) < Z + h * k by linarith)]
  have hn1 : |z x * (1 - Z)| ≤ k * h := by
    rw [abs_mul, abs_of_nonneg hzx.1, abs_sub_comm]
    calc z x * |Z - 1| ≤ 1 * (k * η) := by gcongr; exact hzx.2
      _ ≤ k * h := by linarith
  have hn2 : |h * (1 - k * z x)| ≤ k * h := by
    rw [abs_mul, abs_of_pos hh, mul_comm]
    gcongr
    rw [abs_le]; constructor <;> nlinarith
  have hn : |z x * (1 - Z) + h * (1 - k * z x)| ≤ 2 * (K * h) := by
    calc _ ≤ |z x * (1 - Z)| + |h * (1 - k * z x)| := abs_add_le _ _
      _ ≤ 2 * (K * h) := by linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg (z x * (1 - Z) + h * (1 - k * z x))]
end Rho
end SpecAux
open CorrelatedAuctionComplexity.Main CorrelatedAuctionComplexity.Main.MemL Finset
namespace SpecAux
theorem ord_nodup (S : Finset ℚ) : (ordered S).Nodup := Finset.sort_nodup _ _
theorem ord_mem (S : Finset ℚ) (b : {q // q ∈ S}) : b ∈ ordered S := by
  unfold ordered; rw [Finset.mem_sort]; exact Finset.mem_attach _ _
theorem ord_len (S : Finset ℚ) : (ordered S).length = S.card := by
  unfold ordered; rw [Finset.length_sort, Finset.card_attach]
theorem idx_lt (S : Finset ℚ) (b : {q // q ∈ S}) : (ordered S).idxOf b < S.card := by
  rw [← ord_len]; exact List.idxOf_lt_length_of_mem (ord_mem S b)
theorem sum_bids {β : Type} [AddCommMonoid β] (S : Finset ℚ) (g : ℕ → β) :
    ∑ a ∈ range S.card, g a = ∑ b : {q // q ∈ S}, g ((ordered S).idxOf b) := by
  symm
  apply Finset.sum_bij (fun b _ => (ordered S).idxOf b)
  · intro b _; exact mem_range.2 (idx_lt S b)
  · intro b1 _ b2 _ h; exact (List.idxOf_inj (ord_mem S b1)).1 h
  · intro a ha
    have ha' : a < (ordered S).length := by rw [ord_len]; exact mem_range.1 ha
    exact ⟨(ordered S)[a], mem_univ _, (ord_nodup S).idxOf_getElem a ha'⟩
  · intro b _; rfl
theorem div_mul_add_mod_lt (C K c a : ℕ) (hc : c < C) (ha : a < K) : c * K + a < C * K := by
  have : (c + 1) * K ≤ C * K := Nat.mul_le_mul_right K hc
  nlinarith
theorem cK_div (K c a : ℕ) (ha : a < K) : (c * K + a) / K = c := by
  have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le a) ha
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt ha, zero_add]
theorem cK_mod (K c a : ℕ) (ha : a < K) : (c * K + a) % K = a := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
theorem decomp (C K x : ℕ) (hx : x < C * K) :
    x / K < C ∧ x % K < K ∧ x = x / K * K + x % K := by
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp at hx
    · exact h
  refine ⟨(Nat.div_lt_iff_lt_mul hK).2 hx, Nat.mod_lt _ hK, (Nat.div_add_mod' x K).symm⟩
theorem legalSum_eq (ns : List ℕ) (v : ℚ) (f : ℕ → ℚ) :
    legalSum ns v f = ∑ a ∈ range (kOf ns), if bidAt ns a ≤ v then f a else 0 := by
  unfold legalSum; rw [lsum_filter, lsum_range]; simp
def vC (cl : List (ℕ × ℚ)) (c : ℕ) : ℚ := (cl.getD c (0, 0)).2
def PC (l : List ℕ) (cl : List (ℕ × ℚ)) (c a : ℕ) : Prop := bidAt l a ≤ vC cl c
instance (l : List ℕ) (cl : List (ℕ × ℚ)) (c : ℕ) : DecidablePred (PC l cl c) :=
  fun a => inferInstanceAs (Decidable (bidAt l a ≤ vC cl c))
def blk (K : ℕ) (σ : List ℚ) (c a : ℕ) : ℚ := σ.getD (c * K + a) 0
theorem rhoL_getD (l : List ℕ) (cl : List (ℕ × ℚ)) (h : ℚ) (z : List ℚ) (c a : ℕ)
    (hc : c < cl.length) (ha : a < kOf l) :
    (rhoL l cl h z).getD (c * kOf l + a) 0 =
      if PC l cl c a then rhoB (kOf l) (PC l cl c) h (blk (kOf l) z c) a else 0 := by
  unfold rhoL
  rw [getD_map_range, if_pos (div_mul_add_mod_lt _ _ _ _ hc ha)]
  simp only [cK_div _ _ _ ha, cK_mod _ _ _ ha]
  unfold rhoB ZB kB PC vC blk
  rw [legalSum_eq, legalSum_eq]
  rfl
theorem nashL_getD (l : List ℕ) (cl : List (ℕ × ℚ)) (σ U : List ℚ) (c a : ℕ)
    (hc : c < cl.length) (ha : a < kOf l) :
    (nashL l cl σ U).getD (c * kOf l + a) 0 =
      if PC l cl c a then nashB (kOf l) (PC l cl c) (blk (kOf l) σ c) (blk (kOf l) U c) a else 0 := by
  unfold nashL
  rw [getD_map_range, if_pos (div_mul_add_mod_lt _ _ _ _ hc ha)]
  simp only [cK_div _ _ _ ha, cK_mod _ _ _ ha]
  unfold nashB denB phB utB PC vC blk
  rw [legalSum_eq, lsum_range]
  rfl
theorem UL_getD (l : List ℕ) (cl : List (ℕ × ℚ)) (σ : List ℚ) (c a : ℕ)
    (hc : c < cl.length) (ha : a < kOf l) :
    (UL l cl σ).getD (c * kOf l + a) 0 =
      uQ l cl σ (cl.getD c (0, 0)).1 (cl.getD c (0, 0)).2 (bidAt l a) := by
  unfold UL
  rw [getD_map_range, if_pos (div_mul_add_mod_lt _ _ _ _ hc ha)]
  simp only [cK_div _ _ _ ha, cK_mod _ _ _ ha]
theorem rhoL_length (l : List ℕ) (cl : List (ℕ × ℚ)) (h : ℚ) (z : List ℚ) :
    (rhoL l cl h z).length = cl.length * kOf l := by simp [rhoL]
theorem nashL_length (l : List ℕ) (cl : List (ℕ × ℚ)) (σ U : List ℚ) :
    (nashL l cl σ U).length = cl.length * kOf l := by simp [nashL]
section Sem
variable {s : List Bool} {n : ℕ} {A : DFPA (Fin n)}
theorem kOf_eq (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) :
    kOf (nsOf s) = A.bids.card := (decode_bridge s n A hdec hwf).2.1
theorem nOf_eq (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) :
    nOf (nsOf s) = n := (decode_bridge s n A hdec hwf).1
theorem cl_eq (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) :
    clonesL (nsOf s) = clonesA A := (decode_bridge s n A hdec hwf).2.2.2.2.2
theorem bidAt_eq (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (a : ℕ)
    (ha : a < (ordered A.bids).length) :
    bidAt (nsOf s) a = ((ordered A.bids)[a]).val := by
  have h := (decode_bridge s n A hdec hwf).2.2.2.1
  have hK := kOf_eq hdec hwf
  have ha' : a < kOf (nsOf s) := by rw [hK, ← ord_len]; exact ha
  have h2 : ((List.range (kOf (nsOf s))).map (bidAt (nsOf s)))[a]? =
      ((ordered A.bids).map Subtype.val)[a]? := by rw [h]
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_range ha',
    List.getElem?_eq_getElem ha] at h2
  simpa using h2
theorem bidAt_idx (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (b : A.Bid) :
    bidAt (nsOf s) ((ordered A.bids).idxOf b) = b.val := by
  have hl : (ordered A.bids).idxOf b < (ordered A.bids).length :=
    List.idxOf_lt_length_of_mem (ord_mem _ b)
  rw [bidAt_eq hdec hwf _ hl, List.getElem_idxOf]
theorem type_bounds (hwf : A.WellFormed 1) (i : Fin n) (v : A.TypeAt i) : 0 ≤ v.val ∧ v.val ≤ 1 := by
  have hv := v.property
  simp only [DFPA.types, List.mem_toFinset, List.mem_map] at hv
  obtain ⟨d, hd, hdv⟩ := hv
  have := (hwf.2.2.2.2.1 d hd).2 i
  rw [← hdv]; exact this
theorem clone_mem (c : ℕ) (hc : c < (clonesA A).length) :
    ∃ i : Fin n, ∃ v : A.TypeAt i, (clonesA A).getD c (0, 0) = (i.val, v.val) := by
  rw [List.getD_eq_getElem _ _ hc]
  have hm := List.getElem_mem hc
  unfold clonesA at hm
  simp only [List.mem_flatMap, List.mem_map] at hm
  obtain ⟨i, _, v, _, hv⟩ := hm
  exact ⟨i, v, hv.symm⟩
theorem clone_idx (i : Fin n) (v : A.TypeAt i) :
    (clonesA A).idxOf (i.val, v.val) < (clonesA A).length ∧
    (clonesA A).getD ((clonesA A).idxOf (i.val, v.val)) (0, 0) = (i.val, v.val) := by
  have hm : (i.val, v.val) ∈ clonesA A := by
    unfold clonesA
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨i, List.mem_finRange i, v, ord_mem _ v, rfl⟩
  have hl := List.idxOf_lt_length_of_mem hm
  refine ⟨hl, ?_⟩
  rw [List.getD_eq_getElem _ _ hl, List.getElem_idxOf]
def BL (l : List ℕ) (cl : List (ℕ × ℚ)) (σ : List ℚ) : Prop :=
  ∀ c < cl.length, (∀ a < kOf l, 0 ≤ blk (kOf l) σ c a) ∧
    (∀ a < kOf l, ¬ PC l cl c a → blk (kOf l) σ c a = 0) ∧
    ∑ a ∈ range (kOf l), blk (kOf l) σ c a = 1
theorem pOfL_eq (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (σ : List ℚ)
    (i : Fin n) (v : A.TypeAt i) (b : A.Bid) :
    pOfL A σ i v b = blk (kOf (nsOf s)) σ ((clonesL (nsOf s)).idxOf (i.val, v.val))
      ((ordered A.bids).idxOf b) := by
  rw [cl_eq hdec hwf, kOf_eq hdec hwf]; rfl
theorem vC_idx (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (i : Fin n) (v : A.TypeAt i) :
    vC (clonesL (nsOf s)) ((clonesL (nsOf s)).idxOf (i.val, v.val)) = v.val := by
  unfold vC; rw [cl_eq hdec hwf, (clone_idx i v).2]
theorem PC_idx (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (i : Fin n) (v : A.TypeAt i)
    (b : A.Bid) :
    PC (nsOf s) (clonesL (nsOf s)) ((clonesL (nsOf s)).idxOf (i.val, v.val)) ((ordered A.bids).idxOf b)
      ↔ b.val ≤ v.val := by
  unfold PC; rw [vC_idx hdec hwf, bidAt_idx hdec hwf]
theorem legal_of_BL (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (σ : List ℚ)
    (hBL : BL (nsOf s) (clonesL (nsOf s)) σ) : A.Legal (A.realProfile (pOfL A σ)) := by
  intro i v
  have hc : (clonesL (nsOf s)).idxOf (i.val, v.val) < (clonesL (nsOf s)).length := by
    rw [cl_eq hdec hwf]; exact (clone_idx i v).1
  obtain ⟨h0, hoff, h1⟩ := hBL _ hc
  have hK := kOf_eq hdec hwf
  refine ⟨⟨fun b => ?_, ?_⟩, fun b hb => ?_⟩
  · simp only [DFPA.realProfile]; rw [pOfL_eq hdec hwf]
    exact_mod_cast h0 _ (hK ▸ idx_lt _ b)
  · simp only [DFPA.realProfile]
    simp_rw [pOfL_eq hdec hwf]
    rw [← Rat.cast_sum, ← sum_bids A.bids (fun a => blk (kOf (nsOf s)) σ _ a), ← hK, h1]; simp
  · simp only [DFPA.realProfile]; rw [pOfL_eq hdec hwf]
    rw [hoff _ (hK ▸ idx_lt _ b) (by rw [PC_idx hdec hwf]; exact not_le.2 hb)]; simp
theorem UL_sem (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (c a : ℕ)
    (hc : c < (clonesL (nsOf s)).length) (ha : a < kOf (nsOf s)) :
    ∃ (i : Fin n) (v : A.TypeAt i) (b : A.Bid), vC (clonesL (nsOf s)) c = v.val ∧
      bidAt (nsOf s) a = b.val ∧
      ∀ σ : List ℚ, σ.length = dimL (nsOf s) → BL (nsOf s) (clonesL (nsOf s)) σ →
        (((UL (nsOf s) (clonesL (nsOf s)) σ).getD (c * kOf (nsOf s) + a) 0 : ℚ) : ℝ) =
          A.pureUtility (A.realProfile (pOfL A σ)) i v b := by
  have hc' := hc
  rw [cl_eq hdec hwf] at hc'
  obtain ⟨i, v, hiv⟩ := clone_mem c hc'
  have ha' : a < (ordered A.bids).length := by rw [ord_len, ← kOf_eq hdec hwf]; exact ha
  refine ⟨i, v, (ordered A.bids)[a], ?_, bidAt_eq hdec hwf a ha', fun σ hlen hBL => ?_⟩
  · unfold vC; rw [cl_eq hdec hwf, hiv]
  · rw [UL_getD _ _ _ _ _ hc ha, cl_eq hdec hwf, hiv]
    dsimp only
    rw [← cl_eq hdec hwf, bidAt_eq hdec hwf a ha']
    exact uQ_eq s n A hdec hwf σ hlen (legal_of_BL hdec hwf σ hBL) i v _
theorem UL_bounds (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (σ : List ℚ)
    (hlen : σ.length = dimL (nsOf s)) (hBL : BL (nsOf s) (clonesL (nsOf s)) σ) (c a : ℕ)
    (hc : c < (clonesL (nsOf s)).length) (ha : a < kOf (nsOf s))
    (hP : PC (nsOf s) (clonesL (nsOf s)) c a) :
    |blk (kOf (nsOf s)) (UL (nsOf s) (clonesL (nsOf s)) σ) c a| ≤ 1 := by
  obtain ⟨i, v, b, hv, hb, hU⟩ := UL_sem hdec hwf c a hc ha
  have hbv : b.val ≤ v.val := by unfold PC at hP; rw [hv, hb] at hP; exact hP
  have := (pure_bounds A hwf _ (legal_of_BL hdec hwf σ hBL) i v b).1 hbv
  have e := hU σ hlen hBL
  unfold blk
  rw [abs_le]
  constructor
  · have : (-1 : ℝ) ≤ ((UL (nsOf s) (clonesL (nsOf s)) σ).getD (c * kOf (nsOf s) + a) 0 : ℚ) := by
      rw [e]; linarith
    exact_mod_cast this
  · have : (((UL (nsOf s) (clonesL (nsOf s)) σ).getD (c * kOf (nsOf s) + a) 0 : ℚ) : ℝ) ≤ 1 := by
      rw [e]; linarith
    exact_mod_cast this
theorem UL_lip (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (σ σ' : List ℚ)
    (hlen : σ.length = dimL (nsOf s)) (hBL : BL (nsOf s) (clonesL (nsOf s)) σ)
    (hlen' : σ'.length = dimL (nsOf s)) (hBL' : BL (nsOf s) (clonesL (nsOf s)) σ')
    (ξ : ℚ) (hξ : ∀ y, |σ.getD y 0 - σ'.getD y 0| ≤ ξ) (c a : ℕ)
    (hc : c < (clonesL (nsOf s)).length) (ha : a < kOf (nsOf s)) :
    |blk (kOf (nsOf s)) (UL (nsOf s) (clonesL (nsOf s)) σ) c a -
      blk (kOf (nsOf s)) (UL (nsOf s) (clonesL (nsOf s)) σ') c a| ≤ n * kOf (nsOf s) * ξ := by
  obtain ⟨i, v, b, _, _, hU⟩ := UL_sem hdec hwf c a hc ha
  have hl := pure_lip A hwf _ _ (legal_of_BL hdec hwf σ hBL) (legal_of_BL hdec hwf σ' hBL') (ξ : ℝ)
    (fun i v b => by
      simp only [DFPA.realProfile, pOfL]
      have := hξ ((clonesA A).idxOf (i.val, v.val) * A.bids.card + (ordered A.bids).idxOf b)
      exact_mod_cast this) i v b
  rw [← hU σ hlen hBL, ← hU σ' hlen' hBL', ← kOf_eq hdec hwf] at hl
  unfold blk
  exact_mod_cast hl
end Sem
end SpecAux
open CorrelatedAuctionComplexity.Main CorrelatedAuctionComplexity.Main.MemL Finset
namespace SpecAux
section Cube
variable {s : List Bool} {n : ℕ} {A : DFPA (Fin n)}
theorem vC_nonneg (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (c : ℕ)
    (hc : c < (clonesL (nsOf s)).length) : 0 ≤ vC (clonesL (nsOf s)) c := by
  rw [cl_eq hdec hwf] at hc
  obtain ⟨i, v, hiv⟩ := clone_mem c hc
  unfold vC; rw [cl_eq hdec hwf, hiv]; exact (type_bounds hwf i v).1
theorem zero_bid (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) :
    ∃ a0 < kOf (nsOf s), ∀ c < (clonesL (nsOf s)).length, PC (nsOf s) (clonesL (nsOf s)) c a0 := by
  let b0 : A.Bid := ⟨0, hwf.2.1⟩
  refine ⟨(ordered A.bids).idxOf b0, by rw [kOf_eq hdec hwf]; exact idx_lt _ b0, fun c hc => ?_⟩
  unfold PC; rw [bidAt_idx hdec hwf]; exact vC_nonneg hdec hwf c hc
theorem K_pos (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) : 1 ≤ kOf (nsOf s) := by
  obtain ⟨a0, ha0, _⟩ := zero_bid hdec hwf; omega
theorem hOf_pos (ε : ℚ) (hε : 0 < ε) (K : ℕ) (hK : 1 ≤ K) : 0 < hOf ε K := by
  have hK' : (1 : ℚ) ≤ K := by exact_mod_cast hK
  unfold hOf deltaOf
  have : 0 < min ε 1 := lt_min hε one_pos
  positivity
theorem rho_BL (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (h : ℚ) (hh : 0 < h)
    (z : List ℚ) (hz : ∀ i < dimOf s, 0 ≤ z.getD i 0) :
    BL (nsOf s) (clonesL (nsOf s)) (rhoL (nsOf s) (clonesL (nsOf s)) h z) := by
  intro c hc
  obtain ⟨a0, ha0, hP0⟩ := zero_bid hdec hwf
  have hzb : ∀ a < kOf (nsOf s), PC (nsOf s) (clonesL (nsOf s)) c a →
      0 ≤ blk (kOf (nsOf s)) z c a := fun a ha _ => hz _ (div_mul_add_mod_lt _ _ _ _ hc ha)
  have e : ∀ a < kOf (nsOf s), blk (kOf (nsOf s)) (rhoL (nsOf s) (clonesL (nsOf s)) h z) c a =
      if PC (nsOf s) (clonesL (nsOf s)) c a then
        rhoB (kOf (nsOf s)) (PC (nsOf s) (clonesL (nsOf s)) c) h (blk (kOf (nsOf s)) z c) a else 0 :=
    fun a ha => rhoL_getD _ _ _ _ _ _ hc ha
  refine ⟨fun a ha => ?_, fun a ha hP => ?_, ?_⟩
  · rw [e a ha]; split_ifs with hP
    · exact (rhoB_mem _ _ h hh _ hzb a0 ha0 (hP0 c hc) a ha hP).1
    · exact le_rfl
  · rw [e a ha, if_neg hP]
  · rw [Finset.sum_congr rfl (fun a ha => e a (mem_range.1 ha))]
    exact rhoB_sum _ _ h hh _ hzb a0 ha0 (hP0 c hc)
theorem cube_eq (ε : ℚ) (z : List ℚ) :
    cubeMap ε s z = nashL (nsOf s) (clonesL (nsOf s))
      (rhoL (nsOf s) (clonesL (nsOf s)) (hOf ε (kOf (nsOf s))) z)
      (UL (nsOf s) (clonesL (nsOf s)) (rhoL (nsOf s) (clonesL (nsOf s)) (hOf ε (kOf (nsOf s))) z)) := rfl
theorem blk_le_one (l : List ℕ) (cl : List (ℕ × ℚ)) (σ : List ℚ) (hBL : BL l cl σ) (c a : ℕ)
    (hc : c < cl.length) (ha : a < kOf l) : 0 ≤ blk (kOf l) σ c a ∧ blk (kOf l) σ c a ≤ 1 := by
  obtain ⟨h0, _, h1⟩ := hBL c hc
  exact ⟨h0 a ha, s_le_one _ _ h0 h1 a ha⟩
theorem cube_box (ε : ℚ) (hε : 0 < ε) (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1)
    (z : List ℚ) (hz : ∀ i < dimOf s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1) :
    ∀ i < dimOf s, 0 ≤ (cubeMap ε s z).getD i 0 ∧ (cubeMap ε s z).getD i 0 ≤ 1 := by
  intro x hx
  have hh := hOf_pos ε hε _ (K_pos hdec hwf)
  have hBL := rho_BL hdec hwf _ hh z (fun i hi => (hz i hi).1)
  obtain ⟨hc, ha, hxe⟩ := decomp _ _ x hx
  rw [cube_eq, hxe, nashL_getD _ _ _ _ _ _ hc ha]
  split_ifs with hP
  · have hb := blk_le_one _ _ _ hBL _ _ hc ha
    exact nashB_mem _ _ _ _ _ ha hP hb.1 hb.2
  · exact ⟨le_rfl, zero_le_one⟩
theorem getD_out (σ : List ℚ) (y : ℕ) (hy : σ.length ≤ y) : σ.getD y 0 = 0 :=
  List.getD_eq_default _ _ hy
theorem lip_arith (n K : ℕ) (ξ t : ℚ) (ht : 0 ≤ t) (hξ : ξ = (1 + K) * t) :
    ξ + (1 + K) * (2 * (n * K * ξ) + K * ξ) ≤ 8 * ((n : ℚ) + 2) * ((K : ℚ) + 1) ^ 3 * t := by
  subst hξ
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hK : (0 : ℚ) ≤ K := Nat.cast_nonneg K
  have e : (1 + (K : ℚ)) * t + (1 + K) * (2 * (n * K * ((1 + K) * t)) + K * ((1 + K) * t)) =
      ((1 + K) * t) * (1 + (1 + K) * K * (2 * n + 1)) := by ring
  have h2 : 1 + (1 + (K : ℚ)) * K * (2 * n + 1) ≤ 8 * ((n : ℚ) + 2) * ((K : ℚ) + 1) ^ 2 := by
    nlinarith [mul_nonneg hn hK, mul_nonneg (mul_nonneg hn hK) hK]
  rw [e]
  calc ((1 + (K : ℚ)) * t) * (1 + (1 + K) * K * (2 * n + 1))
      ≤ ((1 + (K : ℚ)) * t) * (8 * ((n : ℚ) + 2) * ((K : ℚ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 8 * ((n : ℚ) + 2) * ((K : ℚ) + 1) ^ 3 * t := by ring
theorem cube_lip (ε : ℚ) (hε : 0 < ε) (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1)
    (z z' : List ℚ) (hz : ∀ i < dimOf s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1)
    (hz' : ∀ i < dimOf s, 0 ≤ z'.getD i 0 ∧ z'.getD i 0 ≤ 1) (δ : ℚ) (hδ : 0 ≤ δ)
    (hzd : ∀ i < dimOf s, |z.getD i 0 - z'.getD i 0| ≤ δ) :
    ∀ i < dimOf s, |(cubeMap ε s z).getD i 0 - (cubeMap ε s z').getD i 0| ≤ LOf ε s * δ := by
  intro x hx
  set l := nsOf s
  set cl := clonesL l
  set K := kOf l
  set h := hOf ε K
  have hh : 0 < h := hOf_pos ε hε _ (K_pos hdec hwf)
  obtain ⟨a0, ha0, hP0⟩ := zero_bid hdec hwf
  set σ := rhoL l cl h z
  set σ' := rhoL l cl h z'
  have hBL : BL l cl σ := rho_BL hdec hwf _ hh z (fun i hi => (hz i hi).1)
  have hBL' : BL l cl σ' := rho_BL hdec hwf _ hh z' (fun i hi => (hz' i hi).1)
  have hlen : σ.length = dimL l := rhoL_length _ _ _ _
  have hlen' : σ'.length = dimL l := rhoL_length _ _ _ _
  set ξ := (1 + (K : ℚ)) * (δ / h)
  have hξ0 : 0 ≤ ξ := by positivity
  have hblkξ : ∀ c < cl.length, ∀ a < K, |blk K σ c a - blk K σ' c a| ≤ ξ := by
    intro c hc a ha
    unfold blk
    rw [rhoL_getD _ _ _ _ _ _ hc ha, rhoL_getD _ _ _ _ _ _ hc ha]
    split_ifs with hP
    · have := rhoB_lip K (PC l cl c) h hh (blk K z c) (blk K z' c)
        (fun a ha _ => (hz _ (div_mul_add_mod_lt _ _ _ _ hc ha)).1)
        (fun a ha _ => (hz' _ (div_mul_add_mod_lt _ _ _ _ hc ha)).1) δ hδ
        (fun a ha _ => hzd _ (div_mul_add_mod_lt _ _ _ _ hc ha)) a0 ha0 (hP0 c hc) a ha hP
      calc _ ≤ (1 + (K : ℚ)) * δ / h := this
        _ = ξ := by ring
    · simpa using hξ0
  have hall : ∀ y, |σ.getD y 0 - σ'.getD y 0| ≤ ξ := by
    intro y
    by_cases hy : y < cl.length * K
    · obtain ⟨hc, ha, hye⟩ := decomp _ _ y hy
      rw [hye]; exact hblkξ _ hc _ ha
    · rw [getD_out σ y (by rw [rhoL_length]; exact not_lt.1 hy),
        getD_out σ' y (by rw [rhoL_length]; exact not_lt.1 hy)]
      simpa using hξ0
  obtain ⟨hc, ha, hxe⟩ := decomp _ _ x hx
  rw [cube_eq, cube_eq, hxe, nashL_getD _ _ _ _ _ _ hc ha, nashL_getD _ _ _ _ _ _ hc ha]
  have hL : LOf ε s * δ = 8 * ((n : ℚ) + 2) * ((K : ℚ) + 1) ^ 3 * (δ / h) := by
    unfold LOf lipOf; rw [nOf_eq hdec hwf]; ring
  rw [hL]
  split_ifs with hP
  · obtain ⟨h0', hoff', h1'⟩ := hBL' _ hc
    have := nashB_lip K (PC l cl (x / K)) (blk K σ (x / K)) (blk K σ' (x / K))
      (blk K (UL l cl σ) (x / K)) (blk K (UL l cl σ') (x / K)) ξ (n * K * ξ) hξ0 (by positivity)
      (fun a ha hP => ⟨(hBL _ hc).2.1 a ha hP, hoff' a ha hP⟩) h0' h1' (fun a ha => hblkξ _ hc a ha)
      (fun a ha hP => UL_bounds hdec hwf σ hlen hBL _ _ hc ha hP)
      (fun a ha _ => UL_lip hdec hwf σ σ' hlen hBL hlen' hBL' ξ hall _ _ hc ha) _ ha hP
    exact this.trans (lip_arith n K ξ (δ / h) (by positivity) rfl)
  · simp; positivity
end Cube
end SpecAux
open CorrelatedAuctionComplexity.Main CorrelatedAuctionComplexity.Main.MemL Finset
namespace SpecAux
theorem sum_sub {n : ℕ} (A : DFPA (Fin n)) (i : Fin n) (v : A.TypeAt i) (F : A.Bid → ℝ) :
    ∑ c : {b : A.Bid // b.val ≤ v.val}, F c.val = ∑ b : A.Bid, if b.val ≤ v.val then F b else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun b : A.Bid => b.val ≤ v.val) (by simp) F).symm
theorem delta_eq (ε : ℚ) (K : ℕ) : deltaOf ε K = 8 * ((K : ℚ) + 1) * hOf ε K := by
  unfold hOf
  have : (8 * ((K : ℚ) + 1)) ≠ 0 := by positivity
  field_simp
theorem delta_le (ε : ℚ) (hε : 0 < ε) (K : ℕ) (hK : 1 ≤ K) : deltaOf ε K ≤ 1 / 16 := by
  unfold deltaOf
  have hK' : (1 : ℚ) ≤ K := by exact_mod_cast hK
  have hm0 : 0 < min ε 1 := lt_min hε one_pos
  have hm1 : min ε 1 ≤ 1 := min_le_right _ _
  have h1 : (min ε 1) ^ 2 ≤ 1 := by nlinarith
  have h2 : (16 : ℚ) ≤ 16 * (K : ℚ) ^ 3 := by
    have : (1 : ℚ) ≤ (K : ℚ) ^ 3 := one_le_pow₀ hK'
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith
theorem Kh_small (ε : ℚ) (hε : 0 < ε) (K : ℕ) (hK : 1 ≤ K) : (K : ℚ) * hOf ε K ≤ 1 / 4 := by
  have hd := delta_le ε hε K hK
  have he := delta_eq ε K
  have hh := hOf_pos ε hε K hK
  have hK0 : (0 : ℚ) ≤ K := Nat.cast_nonneg K
  nlinarith
theorem eta_lt (X h : ℚ) (hX : 0 ≤ X) (hh : 0 < h) :
    0 ≤ X / ((⌈X / h⌉₊ + 1 : ℕ) : ℚ) ∧ X / ((⌈X / h⌉₊ + 1 : ℕ) : ℚ) < h := by
  have hc := Nat.le_ceil (X / h)
  have hM : (0 : ℚ) < ((⌈X / h⌉₊ + 1 : ℕ) : ℚ) := by positivity
  refine ⟨div_nonneg hX hM.le, ?_⟩
  rw [div_lt_iff₀ hM]
  push_cast
  have : X / h * h = X := div_mul_cancel₀ X hh.ne'
  nlinarith
theorem sum_bidsK {β : Type} [AddCommMonoid β] (S : Finset ℚ) (K : ℕ) (hK : K = S.card) (g : ℕ → β) :
    ∑ a ∈ range K, g a = ∑ b : {q // q ∈ S}, g ((ordered S).idxOf b) := by
  subst hK; exact sum_bids S g
section Ans
variable {s : List Bool} {n : ℕ} {A : DFPA (Fin n)}
theorem UL_at (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (σ : List ℚ)
    (hlen : σ.length = dimL (nsOf s)) (hBL : BL (nsOf s) (clonesL (nsOf s)) σ)
    (i : Fin n) (v : A.TypeAt i) (b : A.Bid) :
    ((blk (kOf (nsOf s)) (UL (nsOf s) (clonesL (nsOf s)) σ) ((clonesL (nsOf s)).idxOf (i.val, v.val))
      ((ordered A.bids).idxOf b) : ℚ) : ℝ) = A.pureUtility (A.realProfile (pOfL A σ)) i v b := by
  have hc : (clonesL (nsOf s)).idxOf (i.val, v.val) < (clonesL (nsOf s)).length := by
    rw [cl_eq hdec hwf]; exact (clone_idx i v).1
  have ha : (ordered A.bids).idxOf b < kOf (nsOf s) := by rw [kOf_eq hdec hwf]; exact idx_lt _ b
  have hg : (clonesL (nsOf s)).getD ((clonesL (nsOf s)).idxOf (i.val, v.val)) (0, 0) = (i.val, v.val) := by
    rw [cl_eq hdec hwf]; exact (clone_idx i v).2
  unfold blk
  rw [UL_getD _ _ _ _ _ hc ha, hg, bidAt_idx hdec hwf]
  exact uQ_eq s n A hdec hwf σ hlen (legal_of_BL hdec hwf σ hBL) i v b
theorem clone_MBNE (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (σ : List ℚ)
    (hlen : σ.length = dimL (nsOf s)) (hBL : BL (nsOf s) (clonesL (nsOf s)) σ)
    (ε : ℚ) (hε : 0 < ε) (i : Fin n) (v : A.TypeAt i)
    (hfixL : ∀ a < kOf (nsOf s),
      PC (nsOf s) (clonesL (nsOf s)) ((clonesL (nsOf s)).idxOf (i.val, v.val)) a →
      |nashB (kOf (nsOf s)) (PC (nsOf s) (clonesL (nsOf s)) ((clonesL (nsOf s)).idxOf (i.val, v.val)))
        (blk (kOf (nsOf s)) σ ((clonesL (nsOf s)).idxOf (i.val, v.val)))
        (blk (kOf (nsOf s)) (UL (nsOf s) (clonesL (nsOf s)) σ) ((clonesL (nsOf s)).idxOf (i.val, v.val))) a
       - blk (kOf (nsOf s)) σ ((clonesL (nsOf s)).idxOf (i.val, v.val)) a| < deltaOf ε (kOf (nsOf s))) :
    ∀ b, A.pureUtility (A.realProfile (pOfL A σ)) i v b - ε ≤
      A.utility (A.realProfile (pOfL A σ)) i v := by
  have hleg := legal_of_BL hdec hwf σ hBL
  have hK := kOf_eq hdec hwf
  have hK1 := K_pos hdec hwf
  set l := nsOf s
  set cl := clonesL l
  set K := kOf l
  set c := cl.idxOf (i.val, v.val)
  set β := A.realProfile (pOfL A σ)
  set P := PC l cl c
  set sb := blk K σ c
  set ub := blk K (UL l cl σ) c
  set pu := A.pureUtility β i v
  have hβ : ∀ b, β i v b = (sb ((ordered A.bids).idxOf b) : ℝ) := fun b => by
    show ((pOfL A σ i v b : ℚ) : ℝ) = _
    rw [pOfL_eq hdec hwf]
  have hu : ∀ b, pu b = (ub ((ordered A.bids).idxOf b) : ℝ) := fun b =>
    (UL_at hdec hwf σ hlen hBL i v b).symm
  have hPb : ∀ b : A.Bid, P ((ordered A.bids).idxOf b) ↔ b.val ≤ v.val := fun b => PC_idx hdec hwf i v b
  have hβoff : ∀ b : A.Bid, ¬ b.val ≤ v.val → β i v b = 0 := fun b hb => (hleg i v).2 b (not_le.1 hb)
  have hpb := fun b => pure_bounds A hwf β hleg i v b
  have hutS : ∑ c : {b : A.Bid // b.val ≤ v.val}, β i v c.val * pu c.val =
      ∑ b : A.Bid, β i v b * pu b := by
    rw [sum_sub A i v (fun b => β i v b * pu b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · rfl
    · rw [hβoff b hb, zero_mul]
  have hutB : ((utB K sb ub : ℚ) : ℝ) = ∑ c : {b : A.Bid // b.val ≤ v.val}, β i v c.val * pu c.val := by
    rw [hutS]; unfold utB; push_cast
    rw [sum_bidsK A.bids K hK (fun a => (sb a : ℝ) * (ub a : ℝ))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hβ, hu]
  set utR := ∑ c : {b : A.Bid // b.val ≤ v.val}, β i v c.val * pu c.val
  have hden : ((denB K P sb ub : ℚ) : ℝ) =
      1 + ∑ c : {b : A.Bid // b.val ≤ v.val}, max 0 (pu c.val - utR) := by
    rw [sum_sub A i v (fun b => max 0 (pu b - utR))]
    unfold denB; push_cast
    rw [sum_bidsK A.bids K hK (fun a => (((if P a then phB K sb ub a else 0 : ℚ)) : ℝ))]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b.val ≤ v.val
    · rw [if_pos ((hPb b).2 hb), if_pos hb]
      unfold phB
      rw [Rat.cast_max, Rat.cast_sub, hutB, ← hu]; simp
    · rw [if_neg (fun h => hb ((hPb b).1 h)), if_neg hb]; simp
  have h0 : (0 : ℚ) ∈ A.bids := hwf.2.1
  have hv0 := (type_bounds hwf i v).1
  have : Nonempty {b : A.Bid // b.val ≤ v.val} := ⟨⟨⟨0, h0⟩, hv0⟩⟩
  set m : ℚ := min ε 1
  have hm0 : 0 < m := lt_min hε one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hcard1 : 1 ≤ Fintype.card {b : A.Bid // b.val ≤ v.val} := Fintype.card_pos
  have hcardK : Fintype.card {b : A.Bid // b.val ≤ v.val} ≤ K := by
    rw [hK]
    calc _ ≤ Fintype.card A.Bid := Fintype.card_subtype_le _
      _ = A.bids.card := Fintype.card_coe A.bids
  have hey := CorrelatedAuctionComplexity.Main.MemL.ey_single
    (S := {b : A.Bid // b.val ≤ v.val}) (fun c => pu c.val) (fun c => β i v c.val)
    (fun c => (hpb c.val).1 c.property)
    ⟨fun c => (hleg i v).1.1 c.val, by
      rw [sum_sub A i v (fun b => β i v b), ← (hleg i v).1.2]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with hb
      · rfl
      · rw [hβoff b hb]⟩
    (m : ℝ) (by exact_mod_cast hm0) (by exact_mod_cast hm1) (fun a => by
      have ha : (ordered A.bids).idxOf a.val < K := by rw [hK]; exact idx_lt _ a.val
      have hfa := hfixL _ ha ((hPb a.val).2 a.property)
      have e : ((nashB K P sb ub ((ordered A.bids).idxOf a.val) - sb ((ordered A.bids).idxOf a.val) : ℚ) : ℝ)
          = (β i v a.val + max 0 (pu a.val - utR)) /
              (1 + ∑ c : {b : A.Bid // b.val ≤ v.val}, max 0 (pu c.val - utR)) - β i v a.val := by
        rw [← hden, ← hutB, hβ, hu]
        unfold nashB phB
        push_cast [Rat.cast_max]
        rfl
      have hlt : |(β i v a.val + max 0 (pu a.val - utR)) /
              (1 + ∑ c : {b : A.Bid // b.val ≤ v.val}, max 0 (pu c.val - utR)) - β i v a.val|
          < ((deltaOf ε K : ℚ) : ℝ) := by
        rw [← e]; exact_mod_cast hfa
      refine lt_of_lt_of_le hlt ?_
      have hc1 : (1 : ℝ) ≤ (Fintype.card {b : A.Bid // b.val ≤ v.val} : ℝ) := by exact_mod_cast hcard1
      have hcK : (Fintype.card {b : A.Bid // b.val ≤ v.val} : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcardK
      show (((m ^ 2 / (16 * (K : ℚ) ^ 3)) : ℚ) : ℝ) ≤ _
      push_cast
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have : (Fintype.card {b : A.Bid // b.val ≤ v.val} : ℝ) ^ 3 ≤ (K : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by linarith) hcK 3
      linarith)
  have hutil : A.utility β i v = utR := by
    unfold DFPA.utility; rw [hutS]
  have hutR0 : 0 ≤ utR :=
    Finset.sum_nonneg fun c _ => mul_nonneg ((hleg i v).1.1 c.val) ((hpb c.val).1 c.property).1
  intro b
  rw [hutil]
  by_cases hb : b.val ≤ v.val
  · have := hey ⟨b, hb⟩
    have hmε : (m : ℝ) ≤ ε := by exact_mod_cast min_le_left ε 1
    simp only at this
    linarith
  · have := (hpb b).2 (not_le.1 hb)
    have : (0 : ℝ) < ε := by exact_mod_cast hε
    linarith
end Ans
end SpecAux
open CorrelatedAuctionComplexity.Main CorrelatedAuctionComplexity.Main.MemL Finset
namespace SpecAux
section Fix
variable {s : List Bool} {n : ℕ} {A : DFPA (Fin n)}
theorem approx_fix (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (ε : ℚ) (hε : 0 < ε)
    (z : List ℚ) (hz : ∀ i < dimOf s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1)
    (η : ℚ) (hη0 : 0 ≤ η) (hηh : η < hOf ε (kOf (nsOf s)))
    (hclose : ∀ i < dimOf s, |(cubeMap ε s z).getD i 0 - z.getD i 0| ≤ η)
    (c : ℕ) (hc : c < (clonesL (nsOf s)).length) :
    ∀ a < kOf (nsOf s), PC (nsOf s) (clonesL (nsOf s)) c a →
      |nashB (kOf (nsOf s)) (PC (nsOf s) (clonesL (nsOf s)) c)
        (blk (kOf (nsOf s)) (rhoL (nsOf s) (clonesL (nsOf s)) (hOf ε (kOf (nsOf s))) z) c)
        (blk (kOf (nsOf s)) (UL (nsOf s) (clonesL (nsOf s))
          (rhoL (nsOf s) (clonesL (nsOf s)) (hOf ε (kOf (nsOf s))) z)) c) a
       - blk (kOf (nsOf s)) (rhoL (nsOf s) (clonesL (nsOf s)) (hOf ε (kOf (nsOf s))) z) c a|
        < deltaOf ε (kOf (nsOf s)) := by
  have hK1 := K_pos hdec hwf
  obtain ⟨a0, ha0, hP0⟩ := zero_bid hdec hwf
  have hh := hOf_pos ε hε _ hK1
  have hKh := Kh_small ε hε _ hK1
  have hde := delta_eq ε (kOf (nsOf s))
  have hBL := rho_BL hdec hwf _ hh z (fun i hi => (hz i hi).1)
  set l := nsOf s
  set cl := clonesL l
  set K := kOf l
  set h := hOf ε K
  set σ := rhoL l cl h z
  set P := PC l cl c
  set sb := blk K σ c
  set ub := blk K (UL l cl σ) c
  set zb := blk K z c
  have hzb : ∀ a < K, P a → 0 ≤ zb a ∧ zb a ≤ 1 := fun a ha _ =>
    hz _ (div_mul_add_mod_lt _ _ _ _ hc ha)
  have hT : ∀ a < K, P a → |nashB K P sb ub a - zb a| ≤ η := by
    intro a ha hP
    have := hclose _ (div_mul_add_mod_lt _ _ _ _ hc ha)
    rw [cube_eq, nashL_getD _ _ _ _ _ _ hc ha, if_pos hP] at this
    exact this
  have hsum : ∑ a ∈ range K, (if P a then nashB K P sb ub a else 0) = 1 :=
    nashB_sum K P sb ub (hBL c hc).2.1 (hBL c hc).2.2
  have hZ : |ZB K P zb - 1| ≤ kB K P * η := by
    have e : ZB K P zb - 1 = ∑ a ∈ range K, (if P a then zb a - nashB K P sb ub a else 0) := by
      unfold ZB; rw [← hsum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    rw [e]
    unfold kB
    rw [Finset.sum_mul]
    calc _ ≤ ∑ a ∈ range K, |if P a then zb a - nashB K P sb ub a else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ range K, (if P a then (1 : ℚ) else 0) * η := Finset.sum_le_sum fun a ha => by
          split_ifs with hP
          · rw [abs_sub_comm, one_mul]; exact hT a (mem_range.1 ha) hP
          · simp
  intro a ha hP
  have hρ := rhoB_close K P h η hh hη0 hηh hKh zb hzb hZ a0 ha0 (hP0 c hc) a ha hP
  have hsa : sb a = rhoB K P h zb a := by
    show (rhoL l cl h z).getD (c * K + a) 0 = _
    rw [rhoL_getD _ _ _ _ _ _ hc ha, if_pos hP]
  rw [hsa]
  have hT' := hT a ha hP
  calc |nashB K P sb ub a - rhoB K P h zb a|
      ≤ |nashB K P sb ub a - zb a| + |zb a - rhoB K P h zb a| := abs_sub_le _ _ _
    _ ≤ η + 4 * K * h := by rw [abs_sub_comm (zb a)]; linarith
    _ < deltaOf ε K := by rw [hde]; nlinarith
end Fix
end SpecAux
open CorrelatedAuctionComplexity.Main CorrelatedAuctionComplexity.Main.MemL in
theorem solution (ε : ℚ) (hε : 0 < ε) (s : List Bool) (hs : (dAuctionSearch ε).valid s)
    (z : List ℚ) (hz : z.length = dimOf s)
    (hgrid : ∀ i < dimOf s, ∃ l : ℕ, l ≤ MOf ε s ∧
      z.getD i 0 = min 1 (((dimOf s : ℚ) + 1) * (l : ℚ) / (MOf ε s : ℚ)))
    (hclose : ∀ i < dimOf s, |(cubeMap ε s z).getD i 0 - z.getD i 0| ≤
      ((dimOf s : ℚ) + 1) * ((dimOf s : ℚ) * (2 * ((dimOf s : ℚ) + 1) * (1 + LOf ε s) + 2)) / (MOf ε s : ℚ)) :
    (dAuctionSearch ε).answer s (ansOf ε s z) := by
  obtain ⟨_, n, A, hdec, hwf, _⟩ := hs
  have hK1 := SpecAux.K_pos hdec hwf
  have hh := SpecAux.hOf_pos ε hε _ hK1
  have hz01 : ∀ i < dimOf s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1 := by
    intro i hi
    obtain ⟨m, _, hm⟩ := hgrid i hi
    rw [hm]
    exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hL : 0 ≤ LOf ε s := by unfold LOf lipOf; positivity
  have hX : 0 ≤ ((dimOf s : ℚ) + 1) * ((dimOf s : ℚ) * (2 * ((dimOf s : ℚ) + 1) * (1 + LOf ε s) + 2)) := by
    positivity
  have hη := SpecAux.eta_lt _ _ hX hh
  set σ := rhoL (nsOf s) (clonesL (nsOf s)) (hOf ε (kOf (nsOf s))) z
  have hBL := SpecAux.rho_BL hdec hwf _ hh z (fun i hi => (hz01 i hi).1)
  have hlen : σ.length = dimL (nsOf s) := SpecAux.rhoL_length _ _ _ _
  refine ⟨witness_len ε hε s n A hdec hwf z hz hgrid, n, A, pOfL A σ, hdec, hwf, fun h => by simp at h,
    decode_profile s n A hdec hwf σ hlen, SpecAux.legal_of_BL hdec hwf σ hBL, fun i v b => ?_⟩
  have hc : (clonesL (nsOf s)).idxOf (i.val, v.val) < (clonesL (nsOf s)).length := by
    rw [SpecAux.cl_eq hdec hwf]; exact (SpecAux.clone_idx i v).1
  exact SpecAux.clone_MBNE hdec hwf σ hlen hBL ε hε i v
    (SpecAux.approx_fix hdec hwf ε hε z hz01 _ hη.1 hη.2 hclose _ hc) b
