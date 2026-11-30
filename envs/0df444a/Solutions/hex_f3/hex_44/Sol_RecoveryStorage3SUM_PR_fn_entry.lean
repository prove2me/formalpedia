-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.fn_entry
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:33.410663+00:00
-- url     : https://prove2.me/submissions/92f1c48d-0c9f-476d-ad5e-9db2725af77a

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.PR

namespace RS3_PR9a

open RecoveryStorage3SUM.Rainbow

theorem P_spec (N : ℕ) (hN : 1 ≤ N) : N ≤ primeAbove N ∧ primeAbove N ≤ 2 * N := by
  unfold primeAbove
  refine ⟨(Nat.find_spec (Nat.exists_infinite_primes N)).1, ?_⟩
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  exact le_trans (Nat.find_min' _ ⟨h1.le, hp⟩) h2

theorem P_le_Q (P : ℕ) (g : ℕ → ℕ) : P ≤ collCount P g := by
  unfold collCount
  have hs : (Finset.range P).image (fun u => (u, u)) ⊆
      (Finset.range P ×ˢ Finset.range P).filter fun uv => g uv.1 = g uv.2 := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    simp [hu]
  have h2 := Finset.card_le_card hs
  rwa [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_range] at h2

theorem par_bounds (N T D : ℕ) (f : ℕ → ℕ) (hN : 1 ≤ N) (hTN : T ≤ N) (hD : 1 ≤ D) :
    0 < (params N T D f).P ∧ (params N T D f).P ≤ 2 * N ∧ (params N T D f).m ≤ (params N T D f).P ∧
      (params N T D f).t ≤ N ∧
      (params N T D f).ell ≤ 8 * (params N T D f).P * (params N T D f).l + (params N T D f).P ∧
      (params N T D f).l = D * (Nat.log 2 (N + 2) + 1) := by
  set pr := params N T D f with hpr
  obtain ⟨h1, h2⟩ := P_spec N hN
  have hP : pr.P = primeAbove N := rfl
  have hQ : pr.Q = collCount pr.P (gExt N f) := rfl
  have hl : pr.l = D * (Nat.log 2 (N + 2) + 1) := rfl
  have hM : pr.M0 = pr.P ^ 2 / (32 * pr.Q) := rfl
  have ht : pr.t = Nat.sqrt (T * pr.P / (pr.Q * pr.l)) := rfl
  have hm : pr.m = pr.M0 / pr.t := rfl
  have he : pr.ell = (8 * pr.P * pr.l + pr.m * pr.t - 1) / (pr.m * pr.t) := rfl
  have hPQ : pr.P ≤ pr.Q := hQ ▸ P_le_Q _ _
  have hl1 : 1 ≤ pr.l := by rw [hl]; nlinarith
  have hP0 : 0 < pr.P := by rw [hP]; omega
  have hM0 : pr.M0 ≤ pr.P := by
    rw [hM]; apply Nat.div_le_of_le_mul
    calc pr.P ^ 2 = pr.P * pr.P := sq _
      _ ≤ pr.Q * pr.P := Nat.mul_le_mul_right _ hPQ
      _ ≤ 32 * pr.Q * pr.P := Nat.mul_le_mul_right _ (by omega)
  have hmM : pr.m ≤ pr.M0 := by rw [hm]; exact Nat.div_le_self _ _
  have hmt : pr.m * pr.t ≤ pr.M0 := by rw [hm]; exact Nat.div_mul_le_self _ _
  have htT : pr.t ≤ T := by
    rw [ht]; refine le_trans (Nat.sqrt_le_self _) ?_
    apply Nat.div_le_of_le_mul
    have : pr.P ≤ pr.Q * pr.l := le_trans hPQ (Nat.le_mul_of_pos_right _ hl1)
    calc T * pr.P ≤ T * (pr.Q * pr.l) := Nat.mul_le_mul_left _ this
      _ = pr.Q * pr.l * T := Nat.mul_comm _ _
  have hell : pr.ell ≤ 8 * pr.P * pr.l + pr.P := by
    rw [he]; refine le_trans (Nat.div_le_self _ _) ?_; omega
  exact ⟨hP0, hP ▸ h2, by omega, by omega, hell, hl⟩

theorem chainPt_lt (P : ℕ) (g : ℕ → ℕ) (hP : 0 < P) :
    ∀ {t : ℕ} (hs : Fin t → ℕ × ℕ) (s : ℕ), 1 ≤ t → chainPt P g hs s t < P
  | 0, _, _, h => absurd h (by omega)
  | k + 1, hs, s, _ => by
    simp only [chainPt, dif_pos (Nat.lt_succ_self k), hstep]
    exact Nat.mod_lt _ hP

theorem width (N D bg V : ℕ) (hbg : D + 10 ≤ bg)
    (hV : V ≤ 16 * N * D * (Nat.log 2 (N + 2) + 1) + 3 * N) : V < 2 ^ (wordWidth bg N - 1) := by
  unfold wordWidth
  set L1 := Nat.log 2 (N + 2) + 1 with hL1
  have hNa : N + 2 < 2 ^ L1 := Nat.lt_pow_succ_log_self (by norm_num) (N + 2)
  have hLa : L1 < 2 ^ L1 := Nat.lt_two_pow_self
  have hDb : D < 2 ^ D := Nat.lt_two_pow_self
  set a := 2 ^ L1
  set b := 2 ^ D
  have hb1 : 1 ≤ b := Nat.one_le_two_pow
  have h1 : N * D ≤ a * b := Nat.mul_le_mul (by omega) hDb.le
  have h2 : N * D * L1 ≤ a * b * a := Nat.mul_le_mul h1 hLa.le
  have h3 : a ≤ a * b * a := by
    have : 1 * 1 ≤ b * a := Nat.mul_le_mul hb1 (by omega)
    calc a = a * 1 := (Nat.mul_one a).symm
      _ ≤ a * (b * a) := Nat.mul_le_mul_left _ (by omega)
      _ = a * b * a := (Nat.mul_assoc _ _ _).symm
  have hkey : V < 32 * (a * b * a) := by nlinarith
  have hpow : 32 * (a * b * a) = 2 ^ (5 + L1 + D + L1) := by
    simp only [a, b, pow_add]; ring
  have hL1 : 1 ≤ L1 := by omega
  have hbgL : 5 + L1 + D + L1 ≤ bg * L1 - 1 := by
    have h6 := Nat.mul_le_mul_right L1 hbg
    rw [Nat.add_mul] at h6
    have : D ≤ D * L1 := Nat.le_mul_of_pos_right _ hL1
    omega
  calc V < 2 ^ (5 + L1 + D + L1) := hpow ▸ hkey
    _ ≤ 2 ^ (bg * L1 - 1) := Nat.pow_le_pow_right (by norm_num) hbgL

theorem tq_lt (N : ℕ) (f : ℕ → ℕ) (y x : ℕ) (h : tableQuery N f y = some x) : x < N := by
  unfold tableQuery at h
  have := List.mem_of_mem_head? (Option.mem_def.mpr h)
  simp only [List.mem_filter, List.mem_range] at this
  exact this.1

theorem mem_bound (N T D : ℕ) (f : ℕ → ℕ) (dr : ℕ → ℕ) (V : ℕ)
    (hP0 : 0 < (params N T D f).P) (hNV : N ≤ V) (hPV : (params N T D f).P ≤ V)
    (hmV : (params N T D f).m ≤ V) (htV : (params N T D f).t ≤ V) (heV : (params N T D f).ell ≤ V)
    (hdr : ∀ i, dr i < (params N T D f).P) :
    ∀ x ∈ storedList N T D f dr, -1 ≤ x ∧ x ≤ (V : ℤ) := by
  have key : ∀ v : ℕ, v ≤ V → -1 ≤ (v : ℤ) ∧ (v : ℤ) ≤ (V : ℤ) := fun v hv => ⟨by omega, by omega⟩
  intro x hx
  by_cases h : rainbowRegime (params N T D f)
  · have ht1 : 1 ≤ (params N T D f).t := h.2.1
    simp only [storedList, if_pos h, List.mem_append, List.mem_cons, List.mem_flatMap,
      List.mem_range, List.mem_finRange, true_and, List.not_mem_nil, or_false] at hx
    rcases hx with ((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, _, j, rfl | rfl⟩) | ⟨i, _, p, hp, rfl | rfl⟩
    · exact ⟨by omega, by omega⟩
    · exact key _ hNV
    · exact key _ hPV
    · exact key _ heV
    · exact key _ hmV
    · exact key _ htV
    · exact key _ (by have := hdr (i * blockLen (params N T D f) + (params N T D f).m + 2 * j); simp only [hashes]; omega)
    · exact key _ (by have := hdr (i * blockLen (params N T D f) + (params N T D f).m + 2 * j + 1); simp only [hashes]; omega)
    all_goals
      simp only [tablePairs, List.mem_mergeSort, List.mem_map, List.mem_finRange, true_and] at hp
      obtain ⟨u, rfl⟩ := hp
    · exact key _ (by have := chainPt_lt (params N T D f).P (gExt N f) hP0
                        (hashes (params N T D f) dr i) (starts (params N T D f) dr i u) ht1
                      simp only [chainEnd]; omega)
    · exact key _ (by have := hdr (i * blockLen (params N T D f) + u); simp only [starts]; omega)
  · simp only [storedList, if_neg h, List.mem_append, List.mem_cons, List.mem_map,
      List.mem_range, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨y, _, rfl⟩
    · exact ⟨by omega, by omega⟩
    · exact key _ hNV
    · exact key _ hPV
    · exact key _ heV
    · exact key _ hmV
    · exact key _ htV
    · cases hq : tableQuery N f y with
      | none => exact ⟨le_refl _, show (-1 : ℤ) ≤ (V : ℤ) by omega⟩
      | some z => exact key _ (by have := tq_lt N f y z hq; omega)

end RS3_PR9a

theorem solution (N T D bg : ℕ) (f : ℕ → ℕ) (dr : ℕ → ℕ) (hN : 1 ≤ N) (hT : 1 ≤ T)
    (hTN : T ≤ N) (hf : IsSelfMap N f) (hD : 1 ≤ D) (hbg : D + 10 ≤ bg)
    (hdr : ∀ i, dr i < (params N T D f).P) :
    ∀ a < (storedList N T D f dr).length, -1 ≤ (storedList N T D f dr).getD a 0 ∧
      (storedList N T D f dr).getD a 0 < 2 ^ (wordWidth bg N - 1) := by
  obtain ⟨hP0, hP2, hm, ht, hell, hl⟩ := RS3_PR9a.par_bounds N T D f hN hTN hD
  set V := 8 * (params N T D f).P * (params N T D f).l + (params N T D f).P + N with hV
  have hW : V < 2 ^ (wordWidth bg N - 1) := by
    apply RS3_PR9a.width N D bg V hbg
    rw [hV, hl]
    have : 8 * (params N T D f).P * (D * (Nat.log 2 (N + 2) + 1)) ≤
        8 * (2 * N) * (D * (Nat.log 2 (N + 2) + 1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP2)
    have e1 : 8 * (2 * N) * (D * (Nat.log 2 (N + 2) + 1)) = 16 * N * D * (Nat.log 2 (N + 2) + 1) := by
      ring
    omega
  have hb := RS3_PR9a.mem_bound N T D f dr V hP0 (by omega) (by omega) (by omega) (by omega)
    (by omega) hdr
  intro a ha
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
  obtain ⟨h1, h2⟩ := hb _ (List.getElem_mem ha)
  refine ⟨h1, lt_of_le_of_lt h2 ?_⟩
  exact_mod_cast hW
