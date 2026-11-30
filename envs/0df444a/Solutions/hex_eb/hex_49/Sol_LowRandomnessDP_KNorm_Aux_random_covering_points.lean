-- Prove2me | solution 1 for LowRandomnessDP.KNorm.Aux.random_covering_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:09:18.022039+00:00
-- url     : https://prove2.me/submissions/b45c5b61-dbe7-4cfe-b515-64c1af86bd6a

import Theorems.hex_58.hex_fa.Thm_LowRandomnessDP_KNorm_Aux_periodic_volume
import Theorems.hex_01.hex_48.Thm_LowRandomnessDP_KNorm_Aux_pi_count_tail
import Theorems.hex_77.hex_26.Thm_LowRandomnessDP_KNorm_Aux_pi_miss_all
import Theorems.hex_71.hex_6d.Thm_LowRandomnessDP_KNorm_Aux_kNorm_basic

open MeasureTheory
open scoped ENNReal Pointwise

set_option autoImplicit false

open LowRandomnessDP.KNorm

namespace LRDP_RCP

section geom
variable {d : ℕ} (K : Set (Vec d)) (hK : IsBody K)
include hK

theorem kN_sub_comm (x y : Vec d) : kNorm K (x - y) = kNorm K (y - x) := by
  have := (Aux.kNorm_basic K hK).2.2.1 (x - y)
  rw [neg_sub] at this; exact this.symm

theorem kN_tri (x y z : Vec d) : kNorm K (x - z) ≤ kNorm K (x - y) + kNorm K (y - z) := by
  have := (Aux.kNorm_basic K hK).2.1 (x - y) (y - z)
  simpa using this

theorem kN_nonneg (x : Vec d) : 0 ≤ kNorm K x := (Aux.kNorm_basic K hK).1 x

theorem kN_le_euc (hin : euclideanBall d 1 ⊆ K) (x : Vec d) :
    kNorm K x ≤ Real.sqrt (∑ j, (x j) ^ 2) := by
  have := (Aux.kNorm_basic K hK).2.2.2.2.2.2.2.2.2.2.1 1 one_pos hin x
  simpa using this

theorem euc_le_kN (hout : K ⊆ euclideanBall d (Real.sqrt d)) (hd : 0 < d) (x : Vec d) :
    Real.sqrt (∑ j, (x j) ^ 2) ≤ Real.sqrt d * kNorm K x :=
  (Aux.kNorm_basic K hK).2.2.2.2.2.2.2.2.2.2.2 _ (Real.sqrt_pos.2 (by exact_mod_cast hd)) hout x

theorem kN_smul (t : ℝ) (x : Vec d) : kNorm K (t • x) = |t| * kNorm K x :=
  (Aux.kNorm_basic K hK).2.2.2.1 t x

theorem kN_cont : Continuous (kNorm K) := (Aux.kNorm_basic K hK).2.2.2.2.2.2.1

theorem mem_iff (x : Vec d) : x ∈ K ↔ kNorm K x ≤ 1 := (Aux.kNorm_basic K hK).2.2.2.2.2.1 x

end geom

def zv {d : ℕ} (z : Fin d → ℤ) : Vec d := fun i => (z i : ℝ)

theorem euc_lattice_ge {d : ℕ} (L : ℝ) (hL : 0 ≤ L) (z : Fin d → ℤ) (hz : z ≠ 0) :
    L ≤ Real.sqrt (∑ j, ((L • zv z) j) ^ 2) := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  have h1 : (1 : ℝ) ≤ |(z j : ℝ)| := by
    have : (1 : ℤ) ≤ |z j| := Int.one_le_abs hj
    exact_mod_cast this
  have h2 : L ^ 2 ≤ ((L • zv z) j) ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, zv]
    rw [mul_pow, ← sq_abs (z j : ℝ)]
    have : (1:ℝ) ≤ |(z j : ℝ)| ^ 2 := by nlinarith
    nlinarith [sq_nonneg L, this]
  have h3 : ((L • zv z) j) ^ 2 ≤ ∑ i, ((L • zv z) i) ^ 2 :=
    Finset.single_le_sum (f := fun i => ((L • zv z) i) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)
  calc L = Real.sqrt (L ^ 2) := (Real.sqrt_sq hL).symm
    _ ≤ _ := Real.sqrt_le_sqrt (h2.trans h3)

noncomputable def Lp (d : ℕ) : ℝ := 8 * Real.sqrt d

theorem Lp_pos {d : ℕ} (hd : 0 < d) : 0 < Lp d := by
  unfold Lp; have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd); linarith

theorem lattice_small {d : ℕ} (hd : 0 < d) (K : Set (Vec d)) (hK : IsBody K)
    (hout : K ⊆ euclideanBall d (Real.sqrt d)) (z : Fin d → ℤ)
    (h : kNorm K (Lp d • zv z) ≤ 4) : z = 0 := by
  by_contra hz
  have h1 := euc_lattice_ge (Lp d) (Lp_pos hd).le z hz
  have h1' : Lp d ≤ Real.sqrt (∑ j, (Lp d • zv z) j ^ 2) := h1
  have h2 := euc_le_kN K hK hout hd (Lp d • zv z)
  have hs : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have : Real.sqrt d * kNorm K (Lp d • zv z) ≤ Real.sqrt d * 4 :=
    mul_le_mul_of_nonneg_left h hs.le
  have h3 : Lp d ≤ Real.sqrt d * 4 := h1'.trans (h2.trans this)
  unfold Lp at h3; linarith


def kball {d : ℕ} (K : Set (Vec d)) (q : Vec d) (r : ℝ) : Set (Vec d) := {x | kNorm K (x - q) ≤ r}

def per {d : ℕ} (L : ℝ) (B : Set (Vec d)) : Set (Vec d) := {u | ∃ z : Fin d → ℤ, u + L • zv z ∈ B}

def cube (d : ℕ) (L : ℝ) : Set (Vec d) := {u | ∀ i, 0 ≤ u i ∧ u i < L}

noncomputable def unif (d : ℕ) (L : ℝ) : Measure (Vec d) :=
  (volume (cube d L))⁻¹ • volume.restrict (cube d L)

theorem kball_meas {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) (q : Vec d) (r : ℝ) :
    MeasurableSet (kball K q r) :=
  (isClosed_le ((kN_cont K hK).comp (continuous_id.sub continuous_const)) continuous_const).measurableSet

theorem per_meas {d : ℕ} (L : ℝ) (B : Set (Vec d)) (hB : MeasurableSet B) :
    MeasurableSet (per L B) := by
  have : per L B = ⋃ z : Fin d → ℤ, (fun u => u + L • zv z) ⁻¹' B := by
    ext u; simp [per]
  rw [this]
  exact MeasurableSet.iUnion fun z => measurable_add_const _ hB

theorem vol_kball {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) (q : Vec d) (r : ℝ) (hr : 0 < r) :
    volume (kball K q r) = ENNReal.ofReal (r ^ d) * volume K := by
  have hset : kball K q r = (fun x => x + (-q)) ⁻¹' (r • K) := by
    ext x
    simp only [kball, Set.mem_setOf_eq, Set.mem_preimage]
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_iff K hK, kN_smul K hK, ← sub_eq_add_neg,
      abs_inv, abs_of_pos hr]
    rw [inv_mul_le_iff₀ hr, mul_one]
  rw [hset, measure_preimage_add_right, Measure.addHaar_smul, Module.finrank_fin_fun ℝ,
    abs_of_pos (pow_pos hr d)]

theorem cube_eq {d : ℕ} (L : ℝ) : cube d L = Set.pi Set.univ (fun _ => Set.Ico 0 L) := by
  ext u; simp [cube]

theorem vol_cube {d : ℕ} (L : ℝ) (hL : 0 < L) : volume (cube d L) = ENNReal.ofReal (L ^ d) := by
  rw [cube_eq, Real.volume_pi_Ico]
  simp [ENNReal.ofReal_pow hL.le]

instance unif_prob {d : ℕ} (L : ℝ) [Fact (0 < L)] : IsProbabilityMeasure (unif d L) := by
  have hL : 0 < L := Fact.out
  constructor
  simp only [unif, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_eq_mul]
  rw [vol_cube L hL]
  exact ENNReal.inv_mul_cancel (by simp [pow_pos hL]) ENNReal.ofReal_ne_top

theorem unif_per {d : ℕ} (L : ℝ) (hL : 0 < L) (B : Set (Vec d)) (hB : MeasurableSet B) :
    unif d L (per L B) = volume {u : Vec d | (∀ i, 0 ≤ u i ∧ u i < L) ∧
        ∃ z : Fin d → ℤ, u + L • (fun i => (z i : ℝ)) ∈ B} / ENNReal.ofReal (L ^ d) := by
  simp only [unif, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (per_meas L B hB)]
  rw [vol_cube L hL, ENNReal.div_eq_inv_mul]
  congr 2
  ext u; simp only [per, cube, zv, Set.mem_inter_iff, Set.mem_setOf_eq]; tauto

theorem volK_lt_top {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) : volume K < ⊤ :=
  hK.1.measure_lt_top

theorem volK_pos {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) : 0 < volume K := by
  have hopen : IsOpen {x : Vec d | kNorm K x < 1} :=
    isOpen_lt (kN_cont K hK) continuous_const
  have h0 : kNorm K (0 : Vec d) = 0 := by
    have := kN_smul K hK 0 0; simpa using this
  have hne : ({x : Vec d | kNorm K x < 1}).Nonempty := ⟨0, by simp [h0]⟩
  have hsub : {x : Vec d | kNorm K x < 1} ⊆ K := fun x hx => (mem_iff K hK x).2 (le_of_lt hx)
  exact lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono hsub)

theorem volK_le {d : ℕ} (hd : 0 < d) (K : Set (Vec d)) (hK : IsBody K)
    (hout : K ⊆ euclideanBall d (Real.sqrt d)) : volume K ≤ ENNReal.ofReal (Lp d ^ d) := by
  have hsub : K ⊆ Set.Icc (fun _ => -Real.sqrt d) (fun _ => Real.sqrt d) := by
    intro x hx
    have hx' := hout hx
    simp only [euclideanBall, Set.mem_setOf_eq] at hx'
    have hj : ∀ j, |x j| ≤ Real.sqrt d := by
      intro j
      have h3 : (x j) ^ 2 ≤ ∑ i, (x i) ^ 2 :=
        Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt h3).trans hx'
    exact ⟨fun j => (abs_le.1 (hj j)).1, fun j => (abs_le.1 (hj j)).2⟩
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Icc_pi]
  have hs : (0 : ℝ) ≤ Real.sqrt d := Real.sqrt_nonneg _
  simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (by linarith)
  unfold Lp; linarith

end LRDP_RCP


namespace LRDP_RCP

theorem R1 (V Λ lam a : ℝ) (hV : 0 < V) (hΛ : 0 < Λ) (hlam : 0 ≤ lam) (ha : 3 / 4 ≤ a) :
    lam / 2 ≤ (⌈lam * Λ / V⌉₊ : ℝ) * (a * V / Λ) := by
  have hs : lam * Λ / V ≤ (⌈lam * Λ / V⌉₊ : ℝ) := Nat.le_ceil _
  have hq : 0 ≤ a * V / Λ := by
    apply div_nonneg _ hΛ.le; nlinarith
  have h1 : lam * Λ / V * (a * V / Λ) = lam * a := by
    field_simp
  calc lam / 2 ≤ lam * a := by nlinarith
    _ = lam * Λ / V * (a * V / Λ) := h1.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hq

theorem R2 (V Λ lam ρd : ℝ) (hV : 0 < V) (hΛ : 0 < Λ) (hVΛ : V ≤ Λ) (hlam : 0 ≤ lam)
    (hρ : 1 ≤ ρd) :
    (Real.exp 1 * (⌈lam * Λ / V⌉₊ : ℝ) * (ρd * V / Λ) /
        (⌈Real.exp 2 * (lam + 1) * ρd⌉₊ : ℝ)) ^ (⌈Real.exp 2 * (lam + 1) * ρd⌉₊) ≤
      Real.exp (-(lam / 2)) := by
  set s : ℕ := ⌈lam * Λ / V⌉₊
  set t : ℕ := ⌈Real.exp 2 * (lam + 1) * ρd⌉₊
  have he1 : 1 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hT0 : 0 < Real.exp 2 * (lam + 1) * ρd := by positivity
  have ht : Real.exp 2 * (lam + 1) * ρd ≤ (t : ℝ) := Nat.le_ceil _
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le hT0 ht
  have hs : (s : ℝ) ≤ lam * Λ / V + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hsp : (s : ℝ) * (ρd * V / Λ) ≤ (lam + 1) * ρd := by
    have hp : 0 ≤ ρd * V / Λ := by positivity
    calc (s : ℝ) * (ρd * V / Λ) ≤ (lam * Λ / V + 1) * (ρd * V / Λ) :=
          mul_le_mul_of_nonneg_right hs hp
      _ = lam * ρd + ρd * (V / Λ) := by field_simp
      _ ≤ lam * ρd + ρd * 1 := by
          gcongr
          rw [div_le_one hΛ]; exact hVΛ
      _ = (lam + 1) * ρd := by ring
  have hx0 : 0 ≤ Real.exp 1 * (s : ℝ) * (ρd * V / Λ) / t := by positivity
  have hx : Real.exp 1 * (s : ℝ) * (ρd * V / Λ) / t ≤ Real.exp (-1) := by
    rw [div_le_iff₀ htpos, Real.exp_neg]
    have h2 : Real.exp 1 * ((lam + 1) * ρd) ≤ (Real.exp 1)⁻¹ * t := by
      have : (Real.exp 1)⁻¹ * (Real.exp 2 * (lam + 1) * ρd) = Real.exp 1 * ((lam + 1) * ρd) := by
        rw [he2]; field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    calc Real.exp 1 * (s : ℝ) * (ρd * V / Λ) = Real.exp 1 * ((s : ℝ) * (ρd * V / Λ)) := by ring
      _ ≤ Real.exp 1 * ((lam + 1) * ρd) := mul_le_mul_of_nonneg_left hsp (by positivity)
      _ ≤ _ := h2
  calc (Real.exp 1 * (s : ℝ) * (ρd * V / Λ) / t) ^ t ≤ (Real.exp (-1)) ^ t :=
        pow_le_pow_left₀ hx0 hx t
    _ = Real.exp (-(t : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-(lam / 2)) := by
      apply Real.exp_le_exp.2
      have : lam + 1 ≤ Real.exp 2 * (lam + 1) * ρd := by
        have he : 1 ≤ Real.exp 2 := by rw [he2]; nlinarith
        have : 1 * (lam + 1) * 1 ≤ Real.exp 2 * (lam + 1) * ρd := by gcongr
        linarith
      linarith

theorem bern (d : ℕ) (hd : 0 < d) : (3 : ℝ) / 4 ≤ (1 - 1 / (4 * (d : ℝ))) ^ d := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h := one_add_mul_le_pow (a := -(1 / (4 * (d : ℝ)))) (by
    have : 1 / (4 * (d : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    linarith) d
  have : (d : ℝ) * -(1 / (4 * (d : ℝ))) = -1 / 4 := by field_simp
  rw [this, ← sub_eq_add_neg] at h
  linarith


noncomputable def lam (d : ℕ) : ℝ := 20 * d * Real.log (d + 1)
noncomputable def eta (d : ℕ) : ℝ := 1 / (4 * (d : ℝ))
noncomputable def VK {d : ℕ} (K : Set (Vec d)) : ℝ := (volume K).toReal
noncomputable def sN {d : ℕ} (K : Set (Vec d)) : ℕ := ⌈lam d * Lp d ^ d / VK K⌉₊
noncomputable def rr (d ℓ : ℕ) : ℝ := 1 + 1 / (ℓ : ℝ) + eta d
noncomputable def tt (d ℓ : ℕ) : ℕ := ⌈Real.exp 2 * (lam d + 1) * rr d ℓ ^ d⌉₊

theorem lam_nonneg (d : ℕ) : 0 ≤ lam d := by
  unfold lam
  have : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by have : (0:ℝ) ≤ d := d.cast_nonneg; linarith)
  positivity

theorem eta_pos {d : ℕ} (hd : 0 < d) : 0 < eta d := by
  unfold eta; have : (0:ℝ) < d := by exact_mod_cast hd
  positivity

theorem eta_le {d : ℕ} (hd : 0 < d) : eta d ≤ 1 / 4 := by
  unfold eta; have : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

theorem rr_ge_one (d ℓ : ℕ) (hd : 0 < d) : 1 ≤ rr d ℓ := by
  unfold rr
  have := (eta_pos hd).le
  have : (0 : ℝ) ≤ 1 / (ℓ : ℝ) := by positivity
  linarith

theorem VK_pos {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) : 0 < VK K :=
  ENNReal.toReal_pos (volK_pos K hK).ne' (volK_lt_top K hK).ne

theorem volK_eq {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) : volume K = ENNReal.ofReal (VK K) :=
  (ENNReal.ofReal_toReal (volK_lt_top K hK).ne).symm

theorem VK_le {d : ℕ} (hd : 0 < d) (K : Set (Vec d)) (hK : IsBody K)
    (hout : K ⊆ euclideanBall d (Real.sqrt d)) : VK K ≤ Lp d ^ d :=
  ENNReal.toReal_le_of_le_ofReal (pow_nonneg (Lp_pos hd).le _) (volK_le hd K hK hout)

theorem kN_sub_le {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) (x y : Vec d) :
    kNorm K (x - y) ≤ kNorm K x + kNorm K y := by
  have := (Aux.kNorm_basic K hK).2.1 x (-y)
  rw [(Aux.kNorm_basic K hK).2.2.1 y, ← sub_eq_add_neg] at this
  exact this

theorem disj {d : ℕ} (hd : 0 < d) (K : Set (Vec d)) (hK : IsBody K)
    (hout : K ⊆ euclideanBall d (Real.sqrt d)) (q : Vec d) (r : ℝ) (hr : r ≤ 2) :
    ∀ a ∈ kball K q r, ∀ z : Fin d → ℤ, a + Lp d • (fun i => (z i : ℝ)) ∈ kball K q r → z = 0 := by
  intro a ha z hz
  apply lattice_small hd K hK hout z
  have : Lp d • zv z = (a + Lp d • (fun i => (z i : ℝ)) - q) - (a - q) := by
    show Lp d • zv z = _
    unfold zv; abel
  rw [this]
  have := kN_sub_le K hK (a + Lp d • (fun i => (z i : ℝ)) - q) (a - q)
  simp only [kball, Set.mem_setOf_eq] at ha hz
  linarith

theorem C1 {d : ℕ} (hd : 0 < d) (K : Set (Vec d)) (hK : IsBody K)
    (hout : K ⊆ euclideanBall d (Real.sqrt d)) (q : Vec d) :
    Measure.pi (fun _ : Fin (sN K) => unif d (Lp d))
      {ω | ∀ i, ω i ∉ per (Lp d) (kball K q (1 - eta d))} ≤
      ENNReal.ofReal (Real.exp (-(lam d / 2))) := by
  haveI : Fact (0 < Lp d) := ⟨Lp_pos hd⟩
  have hL := Lp_pos hd
  have hr : 0 < 1 - eta d := by have := eta_le hd; linarith
  have hA := kball_meas K hK q (1 - eta d)
  have hvol : unif d (Lp d) (per (Lp d) (kball K q (1 - eta d))) =
      ENNReal.ofReal ((1 - eta d) ^ d * VK K / Lp d ^ d) := by
    rw [unif_per _ hL _ hA, (Aux.periodic_volume d (Lp d) hL _ hA).2
      (disj hd K hK hout q _ (by have := eta_pos hd; linarith)),
      vol_kball K hK q _ hr, volK_eq K hK, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
      ENNReal.ofReal_div_of_pos (pow_pos hL _)]
  have hq : 0 ≤ (1 - eta d) ^ d * VK K / Lp d ^ d := by
    have := VK_pos K hK; positivity
  refine (Aux.pi_miss_all (unif d (Lp d)) _ (per_meas _ _ hA) (sN K) _ hq hvol.ge).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  apply neg_le_neg
  have h := R1 (VK K) (Lp d ^ d) (lam d) ((1 - eta d) ^ d) (VK_pos K hK) (pow_pos hL _)
    (lam_nonneg d) (by have := bern d hd; unfold eta; exact this)
  unfold sN
  calc lam d / 2 ≤ _ := h
    _ = _ := by ring

theorem C2 {d : ℕ} (hd : 0 < d) (K : Set (Vec d)) (hK : IsBody K)
    (hout : K ⊆ euclideanBall d (Real.sqrt d)) (q : Vec d) (ℓ : ℕ) :
    Measure.pi (fun _ : Fin (sN K) => unif d (Lp d))
      {ω | tt d ℓ ≤ {i : Fin (sN K) | ω i ∈ per (Lp d) (kball K q (rr d ℓ))}.ncard} ≤
      ENNReal.ofReal (Real.exp (-(lam d / 2))) := by
  haveI : Fact (0 < Lp d) := ⟨Lp_pos hd⟩
  have hL := Lp_pos hd
  have hr1 := rr_ge_one d ℓ hd
  have hA := kball_meas K hK q (rr d ℓ)
  have hVpos := VK_pos K hK
  have hvol : unif d (Lp d) (per (Lp d) (kball K q (rr d ℓ))) ≤
      ENNReal.ofReal (rr d ℓ ^ d * VK K / Lp d ^ d) := by
    rw [unif_per _ hL _ hA, ENNReal.ofReal_div_of_pos (pow_pos hL _), ENNReal.ofReal_mul (by positivity),
      ← volK_eq K hK, ← vol_kball K hK q _ (by linarith)]
    exact ENNReal.div_le_div_right (Aux.periodic_volume d (Lp d) hL _ hA).1 _
  have hT0 : 0 < Real.exp 2 * (lam d + 1) * rr d ℓ ^ d := by
    have := lam_nonneg d; positivity
  have ht : 0 < tt d ℓ := Nat.ceil_pos.2 hT0
  refine (Aux.pi_count_tail (unif d (Lp d)) _ (per_meas _ _ hA) (sN K) (tt d ℓ) ht _
    (by positivity) hvol).trans ?_
  apply ENNReal.ofReal_le_ofReal
  exact R2 (VK K) (Lp d ^ d) (lam d) (rr d ℓ ^ d) hVpos (pow_pos hL _) (VK_le hd K hK hout)
    (lam_nonneg d) (one_le_pow₀ hr1)


def Ng (d : ℕ) : ℕ := 32 * d ^ 2

noncomputable def hg (d : ℕ) : ℝ := Lp d / (Ng d : ℝ)

noncomputable def qg (d : ℕ) (m : Fin d → Fin (Ng d)) : Vec d := fun i => hg d * ((m i : ℕ) : ℝ)

def Cov {d : ℕ} (K : Set (Vec d)) (m : Fin d → Fin (Ng d)) : Set (Fin (sN K) → Vec d) :=
  {ω | ∀ i, ω i ∉ per (Lp d) (kball K (qg d m) (1 - eta d))}

def Cnt {d : ℕ} (K : Set (Vec d)) (jm : Fin d × (Fin d → Fin (Ng d))) : Set (Fin (sN K) → Vec d) :=
  {ω | tt d (jm.1 + 1) ≤
    {i : Fin (sN K) | ω i ∈ per (Lp d) (kball K (qg d jm.2) (rr d (jm.1 + 1)))}.ncard}

theorem count_nat (d : ℕ) (hd : 0 < d) : (d + 1) * (32 * d ^ 2) ^ d < (d + 1) ^ (10 * d) := by
  have h2 : 2 ≤ d + 1 := by omega
  have h32 : 32 * d ^ 2 ≤ (d + 1) ^ 7 := by
    have a : 32 ≤ (d + 1) ^ 5 := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ (d + 1) ^ 5 := Nat.pow_le_pow_left h2 5
    have b : d ^ 2 ≤ (d + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 32 * d ^ 2 ≤ (d + 1) ^ 5 * (d + 1) ^ 2 := Nat.mul_le_mul a b
      _ = (d + 1) ^ 7 := by ring
  calc (d + 1) * (32 * d ^ 2) ^ d ≤ (d + 1) * ((d + 1) ^ 7) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h32 d)
    _ = (d + 1) ^ (7 * d + 1) := by rw [← pow_mul, pow_succ, mul_comm]
    _ < (d + 1) ^ (10 * d) := Nat.pow_lt_pow_right (by omega) (by omega)

theorem total_small (d : ℕ) (hd : 0 < d) :
    ((d : ℝ) + 1) * ((Ng d : ℝ) ^ d) * Real.exp (-(lam d / 2)) < 1 := by
  have hc := count_nat d hd
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have hexp : Real.exp (lam d / 2) = ((d : ℝ) + 1) ^ (10 * d) := by
    have : lam d / 2 = ((10 * d : ℕ) : ℝ) * Real.log ((d : ℝ) + 1) := by
      unfold lam; push_cast; ring
    rw [this, Real.exp_nat_mul, Real.exp_log hd1]
  rw [Real.exp_neg, hexp, ← div_eq_mul_inv, div_lt_one (by positivity)]
  have : (((d + 1) * (32 * d ^ 2) ^ d : ℕ) : ℝ) < (((d + 1) ^ (10 * d) : ℕ) : ℝ) := by
    exact_mod_cast hc
  push_cast at this
  unfold Ng; push_cast
  exact this

theorem exists_good {d : ℕ} (hd : 0 < d) (K : Set (Vec d)) (hK : IsBody K)
    (hout : K ⊆ euclideanBall d (Real.sqrt d)) :
    ∃ ω : Fin (sN K) → Vec d, (∀ m, ω ∉ Cov K m) ∧ (∀ jm, ω ∉ Cnt K jm) := by
  haveI : Fact (0 < Lp d) := ⟨Lp_pos hd⟩
  set P := Measure.pi (fun _ : Fin (sN K) => unif d (Lp d))
  set c := ENNReal.ofReal (Real.exp (-(lam d / 2)))
  have h1 : P (⋃ m, Cov K m) ≤ (Ng d ^ d : ℕ) * c := by
    refine (measure_iUnion_fintype_le P _).trans ?_
    refine (Finset.sum_le_sum (fun m _ => C1 hd K hK hout (qg d m))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
  have h2 : P (⋃ jm, Cnt K jm) ≤ (d * Ng d ^ d : ℕ) * c := by
    refine (measure_iUnion_fintype_le P _).trans ?_
    refine (Finset.sum_le_sum (fun jm _ => C2 hd K hK hout (qg d jm.2) (jm.1 + 1))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
  have hlt : P ((⋃ m, Cov K m) ∪ ⋃ jm, Cnt K jm) < 1 := by
    refine (measure_union_le _ _).trans_lt ?_
    refine (add_le_add h1 h2).trans_lt ?_
    rw [← add_mul, ← Nat.cast_add]
    have : ((Ng d ^ d + d * Ng d ^ d : ℕ) : ℝ≥0∞) * c =
        ENNReal.ofReal (((d : ℝ) + 1) * ((Ng d : ℝ) ^ d) * Real.exp (-(lam d / 2))) := by
      rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
      congr 2; push_cast; ring
    rw [this, ENNReal.ofReal_lt_one]
    exact total_small d hd
  by_contra hne
  push Not at hne
  have : (⋃ m, Cov K m) ∪ (⋃ jm, Cnt K jm) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    by_cases h : ∀ m, ω ∉ Cov K m
    · obtain ⟨jm, hjm⟩ := hne ω h
      exact Or.inr (Set.mem_iUnion.2 ⟨jm, hjm⟩)
    · push Not at h
      obtain ⟨m, hm⟩ := h
      exact Or.inl (Set.mem_iUnion.2 ⟨m, hm⟩)
  rw [this, measure_univ] at hlt
  exact lt_irrefl _ hlt


theorem hg_pos {d : ℕ} (hd : 0 < d) : 0 < hg d := by
  unfold hg Ng; have := Lp_pos hd; have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

theorem sqrt_hg {d : ℕ} (hd : 0 < d) : Real.sqrt d * hg d = eta d := by
  unfold hg Ng Lp eta
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hdr.le
  push_cast
  field_simp
  nlinarith [hs]

theorem grid {d : ℕ} (hd : 0 < d) (K : Set (Vec d)) (hK : IsBody K)
    (hin : euclideanBall d 1 ⊆ K) (u : Vec d) (hu : ∀ i, 0 ≤ u i ∧ u i < Lp d) :
    ∃ m : Fin d → Fin (Ng d), kNorm K (u - qg d m) ≤ eta d := by
  have hh := hg_pos hd
  have hN : (Ng d : ℝ) = Lp d / hg d := by
    unfold hg; have : (0 : ℝ) < Ng d := by unfold Ng; positivity
    have := Lp_pos hd
    field_simp
  have hlt : ∀ i, ⌊u i / hg d⌋₊ < Ng d := by
    intro i
    rw [Nat.floor_lt (div_nonneg (hu i).1 hh.le), hN]
    exact div_lt_div_of_pos_right (hu i).2 hh
  refine ⟨fun i => ⟨⌊u i / hg d⌋₊, hlt i⟩, ?_⟩
  have hcoord : ∀ i, (u i - hg d * (⌊u i / hg d⌋₊ : ℝ)) ^ 2 ≤ hg d ^ 2 := by
    intro i
    have a1 : (⌊u i / hg d⌋₊ : ℝ) ≤ u i / hg d := Nat.floor_le (div_nonneg (hu i).1 hh.le)
    have a2 : u i / hg d < (⌊u i / hg d⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have b1 : hg d * (⌊u i / hg d⌋₊ : ℝ) ≤ u i := by
      have := mul_le_mul_of_nonneg_left a1 hh.le; rwa [mul_div_cancel₀ _ hh.ne'] at this
    have b2 : u i < hg d * ((⌊u i / hg d⌋₊ : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left a2 hh; rwa [mul_div_cancel₀ _ hh.ne'] at this
    have c0 : 0 ≤ u i - hg d * (⌊u i / hg d⌋₊ : ℝ) := by linarith
    have c1 : u i - hg d * (⌊u i / hg d⌋₊ : ℝ) ≤ hg d := by nlinarith
    nlinarith
  refine (kN_le_euc K hK hin _).trans ?_
  rw [← sqrt_hg hd]
  have hsum : ∑ j, ((u - qg d (fun i => ⟨⌊u i / hg d⌋₊, hlt i⟩)) j) ^ 2 ≤ d * hg d ^ 2 := by
    calc ∑ j, ((u - qg d (fun i => ⟨⌊u i / hg d⌋₊, hlt i⟩)) j) ^ 2 ≤ ∑ _j : Fin d, hg d ^ 2 :=
          Finset.sum_le_sum (fun j _ => by simpa [qg] using hcoord j)
      _ = d * hg d ^ 2 := by simp
  calc Real.sqrt (∑ j, ((u - qg d (fun i => ⟨⌊u i / hg d⌋₊, hlt i⟩)) j) ^ 2)
      ≤ Real.sqrt (d * hg d ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * hg d := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le]

theorem reduce {d : ℕ} (hd : 0 < d) (v : Vec d) :
    ∃ w : Fin d → ℤ, ∀ i, 0 ≤ (v - Lp d • zv w) i ∧ (v - Lp d • zv w) i < Lp d := by
  have hL := Lp_pos hd
  refine ⟨fun i => ⌊v i / Lp d⌋, fun i => ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zv]
  have a1 : (⌊v i / Lp d⌋ : ℝ) ≤ v i / Lp d := Int.floor_le _
  have a2 : v i / Lp d < (⌊v i / Lp d⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have b1 : Lp d * (⌊v i / Lp d⌋ : ℝ) ≤ v i := by
    have := mul_le_mul_of_nonneg_left a1 hL.le; rwa [mul_div_cancel₀ _ hL.ne'] at this
  have b2 : v i < Lp d * ((⌊v i / Lp d⌋ : ℝ) + 1) := by
    have := mul_lt_mul_of_pos_left a2 hL; rwa [mul_div_cancel₀ _ hL.ne'] at this
  constructor <;> nlinarith

theorem rate {d : ℕ} (hd : 0 < d) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (tt d ℓ : ℝ) ≤ 600 * d * Real.log (d + 1) * Real.exp ((d : ℝ) / ℓ) := by
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hℓr : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  set D := (d : ℝ) * Real.log (d + 1) with hD
  have hlog : Real.log 2 ≤ Real.log ((d : ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hDge : 1 / 2 ≤ D := by
    have : Real.log 2 ≤ D := by
      rw [hD]; nlinarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
    linarith
  set E := Real.exp ((d : ℝ) / ℓ)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hrr : rr d ℓ ^ d ≤ Real.exp (1 / 4) * E := by
    have h1 : rr d ℓ ≤ Real.exp (1 / (ℓ : ℝ) + eta d) := by
      have := Real.add_one_le_exp (1 / (ℓ : ℝ) + eta d); unfold rr; linarith
    calc rr d ℓ ^ d ≤ Real.exp (1 / (ℓ : ℝ) + eta d) ^ d :=
          pow_le_pow_left₀ (by have := rr_ge_one d ℓ hd; linarith) h1 d
      _ = Real.exp (1 / 4) * E := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          unfold eta; field_simp; ring
  have he1 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have he2 : Real.exp 2 ≤ 9 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; have := Real.exp_pos 1; nlinarith
  have he4 : Real.exp (1 / 4) ≤ 3 := by
    have := Real.exp_le_exp.2 (show (1 : ℝ) / 4 ≤ 1 by norm_num); linarith
  have hlam : lam d + 1 ≤ 22 * D := by unfold lam; rw [hD]; linarith
  have hlam0 := lam_nonneg d
  have hceil : (tt d ℓ : ℝ) ≤ Real.exp 2 * (lam d + 1) * rr d ℓ ^ d + 1 := by
    unfold tt
    exact (Nat.ceil_lt_add_one (by have := rr_ge_one d ℓ hd; positivity)).le
  have hstep : Real.exp 2 * (lam d + 1) * rr d ℓ ^ d ≤ 9 * (22 * D) * (3 * E) := by
    have a : 0 ≤ rr d ℓ ^ d := by have := rr_ge_one d ℓ hd; positivity
    have b : rr d ℓ ^ d ≤ 3 * E := hrr.trans (by nlinarith)
    have c : 0 ≤ lam d + 1 := by linarith
    gcongr
  have hfin : 600 * (d : ℝ) * Real.log (d + 1) * E = 600 * D * E := by
    rw [hD]; ring
  rw [hfin]
  nlinarith


theorem zv_add {d : ℕ} (a b : Fin d → ℤ) : zv (a + b) = zv a + zv b := by
  funext i; simp [zv]

theorem zv_sub {d : ℕ} (a b : Fin d → ℤ) : zv (a - b) = zv a - zv b := by
  funext i; simp [zv]

theorem cover_part {d : ℕ} (hd : 0 < d) (K : Set (Vec d)) (hK : IsBody K)
    (hin : euclideanBall d 1 ⊆ K) (ω : Fin (sN K) → Vec d) (hcov : ∀ m, ω ∉ Cov K m) (v : Vec d) :
    ∃ s ∈ {x | ∃ i z, x = ω i + Lp d • zv z}, kNorm K (v - s) ≤ 1 := by
  obtain ⟨w, hw⟩ := reduce hd v
  obtain ⟨m, hm⟩ := grid hd K hK hin _ hw
  have h := hcov m
  simp only [Cov, Set.mem_setOf_eq, not_forall, not_not] at h
  obtain ⟨i, z, hz⟩ := h
  refine ⟨ω i + Lp d • zv (z + w), ⟨i, z + w, rfl⟩, ?_⟩
  have heq : v - (ω i + Lp d • zv (z + w)) =
      (v - Lp d • zv w - qg d m) - (ω i + Lp d • zv z - qg d m) := by
    rw [zv_add, smul_add]; abel
  rw [heq]
  have := kN_sub_le K hK (v - Lp d • zv w - qg d m) (ω i + Lp d • zv z - qg d m)
  simp only [kball, Set.mem_setOf_eq] at hz
  linarith

theorem count_part {d : ℕ} (hd : 0 < d) (K : Set (Vec d)) (hK : IsBody K)
    (hin : euclideanBall d 1 ⊆ K) (hout : K ⊆ euclideanBall d (Real.sqrt d))
    (ω : Fin (sN K) → Vec d) (hcnt : ∀ jm, ω ∉ Cnt K jm) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ d)
    (v : Vec d) :
    CountLe {s ∈ {x | ∃ i z, x = ω i + Lp d • zv z} | kNorm K (s - v) ≤ 1 + 1 / (ℓ : ℝ)}
      (tt d ℓ) := by
  classical
  intro T hT
  rcases T.eq_empty_or_nonempty with hTe | ⟨x0, hx0⟩
  · simp [hTe]
  obtain ⟨w, hw⟩ := reduce hd v
  obtain ⟨m, hm⟩ := grid hd K hK hin _ hw
  set j : Fin d := ⟨ℓ - 1, by omega⟩
  have hj : (j : ℕ) + 1 = ℓ := by simp [j]; omega
  have hc := hcnt (j, m)
  simp only [Cnt, Set.mem_setOf_eq, not_le] at hc
  rw [hj] at hc
  obtain ⟨⟨i0, -⟩, -⟩ := hT x0 hx0
  let φ : Vec d → Fin (sN K) := fun x =>
    if h : ∃ i z, x = ω i + Lp d • zv z then Classical.choose h else i0
  have hφ : ∀ x ∈ T, ∃ z, x = ω (φ x) + Lp d • zv z := by
    intro x hx
    have h := (hT x hx).1
    have e : φ x = Classical.choose h := dif_pos h
    rw [e]
    exact Classical.choose_spec h
  have hrad : ∀ x ∈ T, kNorm K (x - v) ≤ 1 + 1 / (ℓ : ℝ) := fun x hx => (hT x hx).2
  have hmaps : ∀ x ∈ T, φ x ∈ {i : Fin (sN K) | ω i ∈ per (Lp d) (kball K (qg d m) (rr d ℓ))} := by
    intro x hx
    obtain ⟨z, hz⟩ := hφ x hx
    refine ⟨z - w, ?_⟩
    simp only [kball, Set.mem_setOf_eq]
    have heq : ω (φ x) + Lp d • zv (z - w) - qg d m = (x - v) + (v - Lp d • zv w - qg d m) := by
      conv_rhs => rw [hz]
      rw [zv_sub, smul_sub]; abel
    rw [heq]
    refine ((Aux.kNorm_basic K hK).2.1 _ _).trans ?_
    have := hrad x hx
    unfold rr; linarith
  have hinj : Set.InjOn φ T := by
    intro x1 hx1 x2 hx2 he
    obtain ⟨z1, hz1⟩ := hφ x1 hx1
    obtain ⟨z2, hz2⟩ := hφ x2 hx2
    have hzz : z1 - z2 = 0 := by
      apply lattice_small hd K hK hout
      have heq : Lp d • zv (z1 - z2) = x1 - x2 := by
        conv_rhs => rw [hz1, hz2, he]
        rw [zv_sub, smul_sub]; abel
      rw [heq]
      have a := kN_tri K hK x1 v x2
      rw [kN_sub_comm K hK v x2] at a
      have b1 := hrad x1 hx1
      have b2 := hrad x2 hx2
      have : 1 / (ℓ : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast h1
      linarith
    have : z1 = z2 := sub_eq_zero.1 hzz
    calc x1 = ω (φ x1) + Lp d • zv z1 := hz1
      _ = ω (φ x2) + Lp d • zv z2 := by rw [he, this]
      _ = x2 := hz2.symm
  have hfin : T.card ≤ tt d ℓ := by
   calc T.card = (T.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ = ((T.image φ : Finset (Fin (sN K))) : Set (Fin (sN K))).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ {i : Fin (sN K) | ω i ∈ per (Lp d) (kball K (qg d m) (rr d ℓ))}.ncard := by
        apply Set.ncard_le_ncard _ (Set.toFinite _)
        intro i hi
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hi
        obtain ⟨x, hx, rfl⟩ := hi
        exact hmaps x hx
    _ ≤ tt d ℓ := hc.le
  exact_mod_cast hfin

end LRDP_RCP

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 0 < d → ∀ K : Set (Vec d), IsBody K →
      euclideanBall d 1 ⊆ K → K ⊆ euclideanBall d (Real.sqrt d) →
      ∃ (S : Set (Vec d)) (k : ℕ → ℕ), S.Countable ∧
        (∀ v, ∃ s ∈ S, kNorm K (v - s) ≤ 1) ∧
        ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ d → 0 < k ℓ ∧
          (k ℓ : ℝ) ≤ C * d * Real.log (d + 1) * Real.exp ((d : ℝ) / ℓ) ∧
          ∀ v, CountLe {s ∈ S | kNorm K (s - v) ≤ 1 + 1 / (ℓ : ℝ)} (k ℓ) := by
  refine ⟨600, by norm_num, ?_⟩
  intro d hd K hK hin hout
  obtain ⟨ω, hcov, hcnt⟩ := LRDP_RCP.exists_good hd K hK hout
  refine ⟨{x | ∃ i z, x = ω i + LRDP_RCP.Lp d • LRDP_RCP.zv z}, LRDP_RCP.tt d, ?_, ?_, ?_⟩
  · have : {x | ∃ i z, x = ω i + LRDP_RCP.Lp d • LRDP_RCP.zv z} =
        Set.range (fun p : Fin (LRDP_RCP.sN K) × (Fin d → ℤ) =>
          ω p.1 + LRDP_RCP.Lp d • LRDP_RCP.zv p.2) := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_range, Prod.exists]
      constructor
      · rintro ⟨i, z, rfl⟩; exact ⟨i, z, rfl⟩
      · rintro ⟨i, z, rfl⟩; exact ⟨i, z, rfl⟩
    rw [this]; exact Set.countable_range _
  · exact LRDP_RCP.cover_part hd K hK hin ω hcov
  · intro ℓ h1 h2
    refine ⟨?_, LRDP_RCP.rate hd ℓ h1, LRDP_RCP.count_part hd K hK hin hout ω hcnt ℓ h1 h2⟩
    unfold LRDP_RCP.tt
    apply Nat.ceil_pos.2
    have := LRDP_RCP.lam_nonneg d
    have := LRDP_RCP.rr_ge_one d ℓ hd
    positivity
