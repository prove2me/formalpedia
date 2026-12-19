-- Prove2me | solution 1 for Gaps246.enlarged_mass_crt_error
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T05:50:18.02448+00:00
-- url     : https://prove2.me/submissions/9b37542f-8dd2-45c5-8c0f-b8fd630ee45a

import Definitions.hex_bb.hex_01.Def_PG246_MassForm
import Theorems.hex_a5.hex_b2.Thm_cert246Data_paired_divisor_expansion
import Mathlib
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license. Authors: Axiom Math.
Adapted CRT lemmas from PrimeGapsLib Sieve/CRT and Sieve/S1/CRT.
Added the finite support, integer conversion and absolute error assembly.
-/
section
open Finset

namespace Int


theorem coprime_of_modEq {a r M : ℤ} (hmod : a ≡ r [ZMOD M]) (hcop : IsCoprime r M) :
    IsCoprime a M := by
  obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.1 hmod
  rw [show a = r + M * (-s) by linarith]
  exact hcop.add_mul_left_left (-s)


theorem crt2 (a b : ℤ) (hab : IsCoprime a b) (r1 r2 : ℤ) :
    ∃ x : ℤ, x ≡ r1 [ZMOD a] ∧ x ≡ r2 [ZMOD b] := by
  obtain ⟨u, v, huv⟩ := hab
  refine ⟨r1 * (v * b) + r2 * (u * a), Int.modEq_iff_dvd.2 ⟨r1 * u - r2 * u, ?_⟩,
    Int.modEq_iff_dvd.2 ⟨r2 * v - r1 * v, ?_⟩⟩
  · linear_combination (-r1) * huv
  · linear_combination (-r2) * huv


theorem crt2_equiv (a b : ℤ) (hab : IsCoprime a b) (x : ℤ) (p : ℤ) :
    (p ≡ x [ZMOD a] ∧ p ≡ x [ZMOD b]) ↔ p ≡ x [ZMOD a * b] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  exact ⟨fun h ↦ hab.mul_dvd h.1 h.2,
    fun h ↦ ⟨(dvd_mul_right a b).trans h, (dvd_mul_left b a).trans h⟩⟩


theorem crt_equiv {ι : Type*} (s : Finset ι) (M R : ι → ℤ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (M i) (M j)) :
    ∃ x : ℤ, ∀ p, (∀ i ∈ s, p ≡ R i [ZMOD M i]) ↔ p ≡ x [ZMOD ∏ i ∈ s, M i] := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun p ↦ by simp [Int.ModEq]⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih fun i hi j hj hij ↦
      hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    have hcopP : IsCoprime (M a) (∏ i ∈ s, M i) := IsCoprime.prod_right fun i hi ↦
      hcop a (mem_insert_self a s) i (mem_insert_of_mem hi) (by rintro rfl; exact ha hi)
    obtain ⟨y, hy1, hy2⟩ := crt2 (M a) (∏ i ∈ s, M i) hcopP (R a) x
    refine ⟨y, fun p ↦ ?_⟩
    rw [Finset.prod_insert ha, ← crt2_equiv (M a) (∏ i ∈ s, M i) hcopP y p]
    refine ⟨fun hp ↦ ⟨(hp a (mem_insert_self a s)).trans hy1.symm,
      ((hx p).mp fun i hi ↦ hp i (mem_insert_of_mem hi)).trans hy2.symm⟩, ?_⟩
    rintro ⟨hpa, hps⟩ i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hpa.trans hy1
    · exact (hx p).mpr (hps.trans hy2) i hi'

end Int

namespace Nat


theorem abs_sub_cast_eq_dist (a b : ℕ) : |(a : ℝ) - (b : ℝ)| = ((a.dist b : ℕ) : ℝ) := by
  rcases le_total a b with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle))]
    push_cast [Nat.cast_sub hle]
    ring
  · rw [Nat.dist_eq_sub_of_le_right hle, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
    push_cast [Nat.cast_sub hle]
    ring

end Nat

namespace PrimeGaps


theorem primeFactor_large (N : ℝ) (m p : ℕ) (hcop : Nat.Coprime m (primorial ⌊D₀ N⌋₊))
    (hp : p.Prime) (hpm : p ∣ m) : D₀ N < (p : ℝ) := by
  have hpW : ¬ p ∣ primorial ⌊D₀ N⌋₊ := fun hpW ↦
    hp.one_lt.ne' ((Nat.Coprime.coprime_dvd_left hpm hcop).eq_one_of_dvd hpW)
  by_contra! hle
  refine hpW ?_
  unfold primorial
  refine Finset.dvd_prod_of_mem _ ?_
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le (Nat.le_floor hle), hp⟩


theorem lcm_prime_factor_large {k : ℕ} (N : ℝ) (d e : Fin k → ℕ)
    (hcd : (∏ i, d i).Coprime (primorial ⌊D₀ N⌋₊))
    (hce : (∏ i, e i).Coprime (primorial ⌊D₀ N⌋₊))
    (i : Fin k) (p : ℕ) (hp : p.Prime) (hpi : p ∣ Nat.lcm (d i) (e i)) :
    D₀ N < (p : ℝ) := by
  rcases hp.dvd_mul.mp (hpi.trans (Nat.lcm_dvd_mul (d i) (e i))) with hpd | hpe
  · exact primeFactor_large N (∏ i, d i) p hcd hp
      (hpd.trans (Finset.dvd_prod_of_mem d (Finset.mem_univ i)))
  · exact primeFactor_large N (∏ i, e i) p hce hp
      (hpe.trans (Finset.dvd_prod_of_mem e (Finset.mem_univ i)))


theorem D0_tendsto_atTop : Filter.Tendsto D₀ Filter.atTop Filter.atTop := by
  unfold D₀
  exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)


theorem exists_shift_gap_threshold {k : ℕ} (h : Fin k → ℕ) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ i j : Fin k, i ≠ j → ((h i).dist (h j) : ℝ) + 1 ≤ D₀ N := by
  set T : ℝ := (∑ p : Fin k × Fin k, ((h p.1).dist (h p.2) : ℝ)) + 1 with hT
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (D0_tendsto_atTop.eventually_ge_atTop T)
  refine ⟨max M 3, le_max_right _ _, fun N hN i j hij ↦ ?_⟩
  have hbig : T ≤ D₀ N := hM N (le_trans (le_max_left _ _) hN)
  have hle : ((h i).dist (h j) : ℝ) ≤ ∑ p : Fin k × Fin k, ((h p.1).dist (h p.2) : ℝ) :=
    Finset.single_le_sum (f := fun p : Fin k × Fin k ↦ ((h p.1).dist (h p.2) : ℝ))
      (fun p _ ↦ by positivity) (Finset.mem_univ (i, j))
  rw [hT] at hbig
  linarith

end PrimeGaps
open Filter Int Nat Topology Real
open scoped Finset
namespace Int


private lemma aux_count_modeq (a b q : ℤ) (hq : 0 < q) (r : ℤ) :
    #{n ∈ (Finset.Ico a b) | n ≡ r [ZMOD q]} =
      #(Finset.Ico (⌈((a - r : ℤ) : ℚ) / q⌉) (⌈((b - r : ℤ) : ℚ) / q⌉)) := by
  have h := Int.Ico_filter_modEq_card a b hq r
  rw [← Int.toNat_eq_max] at h
  rw [Int.card_Ico]
  push_cast at h ⊢
  exact_mod_cast h


private lemma aux_count_bound (a b q : ℤ) (hq : 0 < q) (r : ℤ) (hab : a ≤ b) :
    |(#{n ∈ (Finset.Ico a b) | n ≡ r [ZMOD q]} : ℝ) - ((b : ℝ) - a) / q| ≤ 1 := by
  rw [aux_count_modeq a b q hq r]
  set A := ((a : ℝ) - r) / q with hA
  set B := ((b : ℝ) - r) / q with hB
  have ecA : ⌈((a - r : ℤ) : ℚ) / q⌉ = ⌈A⌉ := by
    rw [← Rat.ceil_cast (α := ℝ) (((a - r : ℤ) : ℚ) / q)]; congr 1; rw [hA]; push_cast; ring
  have ecB : ⌈((b - r : ℤ) : ℚ) / q⌉ = ⌈B⌉ := by
    rw [← Rat.ceil_cast (α := ℝ) (((b - r : ℤ) : ℚ) / q)]; congr 1; rw [hB]; push_cast; ring
  have hAB : A ≤ B := by rw [hA, hB]; gcongr
  have hcd : ⌈A⌉ ≤ ⌈B⌉ := Int.ceil_le_ceil hAB
  have hcard : (#(Finset.Ico ⌈A⌉ ⌈B⌉) : ℝ) = (⌈B⌉ : ℝ) - ⌈A⌉ := by
    rw [Int.card_Ico]
    exact_mod_cast Int.toNat_of_nonneg (show (0 : ℤ) ≤ ⌈B⌉ - ⌈A⌉ by omega)
  have hBA : ((b : ℝ) - a) / q = B - A := by rw [hA, hB]; field_simp; ring
  rw [ecA, ecB, hcard, hBA, abs_le]
  have ha := Int.le_ceil A
  have hb := Int.le_ceil B
  have ha' := Int.ceil_lt_add_one A
  have hb' := Int.ceil_lt_add_one B
  constructor <;> linarith

end Int

namespace PrimeGaps



def qMod {k : ℕ} (W : ℕ) (d e : Fin k → ℕ) : ℕ := W * ∏ i, Nat.lcm (d i) (e i)


def PairwiseCoprimeModuli {k : ℕ} (W : ℕ) (m : Fin k → ℕ) : Prop :=
  Pairwise (Function.onFun Nat.Coprime (Fin.cons W m : Fin (k + 1) → ℕ))


noncomputable def Scount {k : ℕ} (H : Fin k → ℕ) (N W v₀ : ℕ) (d e : Fin k → ℕ) : ℕ :=
  #{n ∈ (Finset.Ioc (N : ℤ) (2 * N : ℤ)) |
      (n : ℤ) ≡ (v₀ : ℤ) [ZMOD (W : ℤ)] ∧ ∀ i, ((Nat.lcm (d i) (e i) : ℤ)) ∣ (n + H i)}


lemma lem_qMod_pos {k : ℕ} (W : ℕ) (d e : Fin k → ℕ)
    (hW : 0 < W) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) : 0 < qMod W d e :=
  Nat.mul_pos hW <| Finset.prod_pos fun i _ ↦ Nat.lcm_pos (hd i) (he i)

lemma lem_coprime_branch {k : ℕ} (H : Fin k → ℕ) (N W : ℕ) (v₀ : ℕ) (d e : Fin k → ℕ)
    (hW : 0 < W) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hpc : PairwiseCoprimeModuli W (fun i ↦ Nat.lcm (d i) (e i))) :
    |(Scount H N W v₀ d e : ℝ) - N / (qMod W d e : ℝ)| ≤ 1 := by
  classical
  set fnat : Fin (k + 1) → ℕ := Fin.cons W (fun i ↦ Nat.lcm (d i) (e i)) with hfnat
  set M : Fin (k + 1) → ℤ := fun j ↦ ((fnat j : ℕ) : ℤ) with hM
  set Rres : Fin (k + 1) → ℤ := Fin.cons (v₀ : ℤ) (fun i ↦ - H i) with hRres
  have hcopZ : ∀ a b : Fin (k + 1), a ≠ b → IsCoprime (M a) (M b) := fun a b hab ↦ by
    rw [hM, Nat.isCoprime_iff_coprime]; exact hpc hab
  have hqprodNat : (∏ j, fnat j) = qMod W d e := by rw [hfnat, Fin.prod_cons]; rfl
  have hqprod : ((qMod W d e : ℕ) : ℤ) = ∏ j, M j := by rw [← hqprodNat, Nat.cast_prod]
  obtain ⟨r₀, hr₀iff⟩ := Int.crt_equiv (Finset.univ : Finset (Fin (k + 1))) M Rres
      (fun i _ j _ hij ↦ hcopZ i j hij)
  have hjiff : ∀ n : ℤ, (∀ j, n ≡ Rres j [ZMOD M j]) ↔ n ≡ r₀ [ZMOD (∏ j, M j)] := fun n ↦ by
    simpa [Finset.mem_univ] using hr₀iff n
  have hPjiff : ∀ n : ℤ, ((n : ℤ) ≡ (v₀ : ℤ) [ZMOD (W : ℤ)] ∧ ∀ i, ((Nat.lcm (d i) (e i) : ℤ)) ∣
        (n + H i)) ↔
      (∀ j, n ≡ Rres j [ZMOD M j]) := by
    intro n
    constructor
    · rintro ⟨h0, hi⟩ j
      refine Fin.cases ?_ ?_ j
      · simpa only [hRres, hM, hfnat, Fin.cons_zero] using h0
      · intro i
        simp only [hRres, hM, hfnat, Fin.cons_succ]
        rw [Int.modEq_iff_dvd, show -(H i : ℤ) - n = -(n + H i) by ring]
        exact dvd_neg.mpr (hi i)
    · refine fun h ↦ ⟨by simpa only [hRres, hM, hfnat, Fin.cons_zero] using h 0, fun i ↦ ?_⟩
      have hs := h i.succ
      simp only [hRres, hM, hfnat, Fin.cons_succ] at hs
      rw [Int.modEq_iff_dvd, show -(H i : ℤ) - n = -(n + H i) by ring, dvd_neg] at hs
      exact hs
  have hPiff : ∀ n : ℤ, ((n : ℤ) ≡ (v₀ : ℤ) [ZMOD (W : ℤ)] ∧ ∀ i, ((Nat.lcm (d i) (e i) : ℤ)) ∣
        (n + H i)) ↔
      n ≡ r₀ [ZMOD ((qMod W d e : ℕ) : ℤ)] := fun n ↦ by rw [hPjiff n, hjiff n, hqprod]
  set q : ℤ := ((qMod W d e : ℕ) : ℤ) with hqdef
  have hqpos : 0 < q := by rw [hqdef]; exact_mod_cast lem_qMod_pos W d e hW hd he
  set qr : ℝ := (qMod W d e : ℝ) with hqrdef
  have hqr_eq : (q : ℝ) = qr := by rw [hqdef, hqrdef]; push_cast; ring
  have hScount : Scount H N W v₀ d e =
      #{n ∈ (Finset.Ioc (N : ℤ) (2 * N : ℤ)) | n ≡ r₀ [ZMOD q]} := by
    unfold Scount
    exact congrArg _ (Finset.filter_congr fun n _ ↦ by simpa only [hqdef] using hPiff n)
  have hset : Finset.Ioc (N : ℤ) (2 * N : ℤ) = Finset.Ico (N + 1 : ℤ) (2 * N + 1 : ℤ) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hScount, hset]
  have hb := Int.aux_count_bound (N + 1 : ℤ) (2 * N + 1 : ℤ) q hqpos r₀ (by omega)
  have hlength : (((2 * N + 1 : ℤ) : ℝ) - ((N + 1 : ℤ) : ℝ)) / (q : ℝ) = (N : ℝ) / qr := by
    rw [hqr_eq]; push_cast; ring
  rwa [hlength] at hb


lemma lem_noncoprime_branch {k : ℕ} (H : Fin k → ℕ)
    (hHinj : Function.Injective H) (N W : ℕ) (v₀ : ℕ) (d e : Fin k → ℕ)
    (hW : W = primorial ⌊D₀ N⌋₊)
    (hbig : ∀ (i : Fin k) (p : ℕ), p.Prime → p ∣ Nat.lcm (d i) (e i) → (D₀ N) < (p : ℝ))
    (hthresh : ∀ i j : Fin k, i ≠ j → (|((H i : ℤ) - (H j : ℤ))| : ℝ) ≤ D₀ N)
    (hnpc : ¬ PairwiseCoprimeModuli W (fun i ↦ Nat.lcm (d i) (e i))) :
    Scount H N W v₀ d e = 0 := by
  rw [PairwiseCoprimeModuli, Pairwise] at hnpc
  push Not at hnpc
  obtain ⟨a, b, hab, hncop⟩ := hnpc
  set f : Fin (k + 1) → ℕ := Fin.cons W (fun i ↦ Nat.lcm (d i) (e i)) with hf
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hncop
  have hpa : p ∣ f a := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpb : p ∣ f b := hpg.trans (Nat.gcd_dvd_right _ _)
  have hpW_le : p ∣ W → (p : ℝ) ≤ (⌊D₀ N⌋₊ : ℝ) := fun hpW ↦ by
    exact_mod_cast (hp.dvd_primorial_iff (n := ⌊D₀ N⌋₊)).mp (hW ▸ hpW)
  have hcross : ∀ i : Fin k, p ∣ W → p ∣ Nat.lcm (d i) (e i) → False := by
    intro i hpW hpi
    have h1 : D₀ N < (p : ℝ) := hbig i p hp hpi
    have h2 : (p : ℝ) ≤ (⌊D₀ N⌋₊ : ℝ) := hpW_le hpW
    rcases le_or_gt 0 (D₀ N) with hpos | hneg
    · linarith [Nat.floor_le hpos]
    · rw [Nat.floor_eq_zero.mpr (by linarith : D₀ N < 1), Nat.cast_zero] at h2
      have : (0 : ℝ) < p := by exact_mod_cast hp.pos
      linarith
  have hdiag : ∀ i j : Fin k, i ≠ j → p ∣ Nat.lcm (d i) (e i) → p ∣ Nat.lcm (d j) (e j) →
      Scount H N W v₀ d e = 0 := by
    intro i j hij hpi hpj
    unfold Scount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro n - ⟨-, hdvd⟩
    have hsub : (p : ℤ) ∣ ((H i : ℤ) - (H j : ℤ)) := by
      simpa using dvd_sub ((Int.natCast_dvd_natCast.mpr hpi).trans (hdvd i))
        ((Int.natCast_dvd_natCast.mpr hpj).trans (hdvd j))
    have hne : ((H i : ℤ) - (H j : ℤ)) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hij (hHinj (by exact_mod_cast h))
    have hple : (p : ℝ) ≤ (|((H i : ℤ) - (H j : ℤ))| : ℝ) := by
      exact_mod_cast Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hsub)
    linarith [hbig i p hp hpi, hthresh i j hij]
  rcases Fin.eq_zero_or_eq_succ a with ha | ⟨i, ha⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with hb | ⟨j, hb⟩ <;>
    subst ha <;> subst hb <;> simp only [hf, Fin.cons_zero, Fin.cons_succ] at hpa hpb
  · exact absurd rfl hab
  · exact (hcross j hpa hpb).elim
  · exact (hcross i hpb hpa).elim
  · exact hdiag i j (fun h ↦ hab (by rw [h])) hpa hpb


lemma lem_threshold_exists {k : ℕ} (H : Fin k → ℕ) : ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ i j : Fin k, i ≠ j → (|((H i : ℤ) - (H j : ℤ))| : ℝ) ≤ D₀ N := by
  obtain ⟨N₀, hN₀3, hN₀⟩ := exists_shift_gap_threshold H
  refine ⟨N₀, hN₀3, fun N hN i j hij ↦ ?_⟩
  rw [show (|((H i : ℤ) - (H j : ℤ))| : ℝ) = ((H i).dist (H j) : ℝ) by
    push_cast; rw [Nat.abs_sub_cast_eq_dist (H i) (H j)]]
  linarith [hN₀ (N : ℝ) hN i j hij]
end PrimeGaps
end
open PrimeGaps PG246Weights Finset
open scoped PrimeGaps.sieveModulus

theorem solution {k : ℕ} (h : Fin k → ℕ) (hinj : Function.Injective h) :
    ∃ T : ℝ, ∀ N : ℕ, T ≤ (N : ℝ) → ∀ (v : ZMod (W N)) (δ θ ε : ℝ)
      (F : EuclideanSpace ℝ (Fin k) → ℝ),
      |S₁ h (lambdaEps k N δ θ ε F) N v - massMain k N δ θ ε F| ≤
        coeffNorm k N δ θ ε F ^ 2 := by
  classical
  obtain ⟨T, _, ht⟩ := lem_threshold_exists h
  refine ⟨T, ?_⟩
  intro N hN v δ θ ε F
  letI : NeZero (W N) := ⟨PrimeGaps.W_ne_zero⟩
  let D := PG246Weights.domain k N δ θ ε
  let l := lambdaEps k N δ θ ε F
  have supp : ∀ d, d ∉ D → l d = 0 := by
    intro d hd
    unfold l lambdaEps
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro r hr
    exfalso
    obtain ⟨hr, hdv⟩ := mem_filter.mp hr
    unfold tuples at hr
    obtain ⟨hr, hc, hsq⟩ := mem_filter.mp hr
    obtain ⟨hp, hb⟩ := mem_filter.mp hr
    have hdr : ∏ i, d i ∣ ∏ i, r i := prod_dvd_prod_of_dvd _ _ fun i _ => hdv i
    apply hd
    unfold D PG246Weights.domain tuples
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hdr).trans hb⟩,
      hc.coprime_dvd_left hdr, hsq.squarefree_of_dvd hdr⟩
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hi := mem_Icc.mp (Fintype.mem_piFinset.mp hp i)
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (hdv i) hi.1, (Nat.le_of_dvd hi.1 (hdv i)).trans hi.2⟩
  have prop (d : Fin k → ℕ) (hd : d ∈ D) :
      (∀ i, 0 < d i) ∧ (∏ i, d i).Coprime (W N) := by
    unfold D PG246Weights.domain tuples at hd
    obtain ⟨hd, hc, _⟩ := mem_filter.mp hd
    exact ⟨fun i => (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hd).1 i)).1, hc⟩
  let X := (Ioc N (2*N)).filter (fun n : ℕ => (n : ZMod (W N)) = v)
  let Y := fun d e : Fin k → ℕ => X.filter (fun n => ∀ i, Nat.lcm (d i) (e i) ∣ n + h i)
  have conv (d e : Fin k → ℕ) : (Y d e).card = Scount h N (W N) v.val d e := by
    have iff (n : ℕ) : n ∈ Y d e ↔
        (n : ℤ) ∈ (Ioc (N : ℤ) (2 * N : ℤ)).filter (fun a =>
        a ≡ (v.val : ℤ) [ZMOD (W N : ℤ)] ∧ ∀ i, (Nat.lcm (d i) (e i) : ℤ) ∣ a + h i) := by
      have hv : (n : ZMod (W N)) = v ↔ (n : ℤ) ≡ (v.val : ℤ) [ZMOD (W N : ℤ)] := by
        conv => lhs; rhs; rw [← ZMod.natCast_zmod_val v]
        rw [ZMod.natCast_eq_natCast_iff]
        simp only [Nat.ModEq, Int.ModEq, ← Int.natCast_mod, Int.natCast_inj]
      simp only [Y, X, mem_filter, mem_Ioc, hv, and_assoc]
      norm_cast
    unfold Scount
    refine card_bij (fun n _ => (n : ℤ)) (fun n hn => (iff n).mp hn)
      (fun a _ b _ hab => Int.natCast_inj.mp hab) ?_
    intro z hz
    have hz0 := (mem_Ioc.mp (mem_filter.mp hz).1).1
    have heq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
    exact ⟨z.toNat, (iff z.toNat).mpr (by rw [heq]; exact hz), heq⟩
  have err (d : Fin k → ℕ) (hd : d ∈ D) (e : Fin k → ℕ) (he : e ∈ D) :
      |((Y d e).card : ℝ) - density N d e| ≤ 1 := by
    rw [conv]
    obtain ⟨pd,cd⟩ := prop d hd
    obtain ⟨pe,ce⟩ := prop e he
    unfold density
    split
    · exact lem_coprime_branch h N (W N) v.val d e W_pos pd pe (by assumption)
    · rename_i hbad
      rw [lem_noncoprime_branch h hinj N (W N) v.val d e rfl
        (lcm_prime_factor_large N d e cd ce) (ht N hN) hbad]
      norm_num
  have eq : S₁ h l N v = ∑ d ∈ D, ∑ e ∈ D, l d * l e * ((Y d e).card : ℝ) :=
    (cert246Data.paired_divisor_expansion h l D supp N v).1
  change |S₁ h l N v - ∑ d ∈ D, ∑ e ∈ D, l d * l e * density N d e| ≤ (∑ d ∈ D, |l d|)^2
  rw [eq, ← sum_sub_distrib, pow_two, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  rw [← mul_sub, abs_mul, abs_mul]
  exact mul_le_of_le_one_right (by positivity) (err d hd e he)
