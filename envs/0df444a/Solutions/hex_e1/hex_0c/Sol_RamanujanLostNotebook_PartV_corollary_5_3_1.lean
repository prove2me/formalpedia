-- Prove2me | solution 1 for RamanujanLostNotebook.PartV.corollary_5_3_1
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T07:24:00.428625+00:00
-- url     : https://prove2.me/submissions/ce303ba7-eb9c-4c6c-8d8f-a64d24241560

import Mathlib
import Definitions.hex_f2.hex_5e.Def_RamanujanLostNotebook_PartV_ch05_mtcM1
import Definitions.hex_76.hex_91.Def_RamanujanLostNotebook_PartV_ch05_mtcM2
import Definitions.hex_40.hex_82.Def_RamanujanLostNotebook_PartV_ch05_mtcM3
import Definitions.hex_0c.hex_1d.Def_RamanujanLostNotebook_PartV_ch05_mtcM4
import Definitions.hex_d4.hex_fd.Def_RamanujanLostNotebook_PartV_ch05_mtcM5

open RamanujanLostNotebook.PartV

open Filter Topology
noncomputable section
set_option maxHeartbeats 1200000

private structure Disk (q : ℂ) : Prop where
  nz : q ≠ 0
  lt : ‖q‖ < 1

private def P (a q : ℂ) := ∏' i : ℕ, (1 - a * q ^ i)
private def J (q : ℂ) := P q q
private def sg (j : ℤ) : ℂ := (-1) ^ j

variable {q r x : ℂ}

private lemma Disk.pow (h : Disk q) {m : ℕ} (hm : 0 < m) : Disk (q ^ m) :=
  ⟨pow_ne_zero _ h.nz, by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h.lt hm.ne'⟩

private lemma Disk.pos (h : Disk q) : 0 < ‖q‖ := norm_pos_iff.mpr h.nz

private lemma Disk.ne (h : Disk q) : 1 - q ≠ 0 :=
  sub_ne_zero.mpr fun e => h.lt.ne (e ▸ norm_one : ‖q‖ = 1)

private lemma Disk.fac (h : Disk q) (hx : ‖x‖ < 1) (n : ℕ) : 1 - x * q ^ n ≠ 0 := by
  refine sub_ne_zero.mpr fun he => ?_
  have : ‖x * q ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) h.lt.le)) hx
  rw [← he, norm_one] at this
  exact lt_irrefl _ this

private lemma ps (a q : ℂ) (n : ℕ) :
    qPoch a q (n+1) = qPoch a q n * (1 - a * q^n) := Finset.prod_range_succ _ _

private lemma Disk.pm (h : Disk q) (a : ℂ) : Multipliable fun i : ℕ => 1 - a * q^i := by
  simp only [sub_eq_add_neg]
  exact multipliable_one_add_of_summable
    (((summable_geometric_of_norm_lt_one h.lt).mul_left a).neg.norm)

private lemma Disk.plim (h : Disk q) (a : ℂ) :
    Tendsto (qPoch a q) atTop (𝓝 (P a q)) := (h.pm a).hasProd.tendsto_prod_nat

private lemma Disk.pnz (h : Disk q) (hx : ‖x‖ < 1) : P x q ≠ 0 := by
  simp only [P, sub_eq_add_neg]
  exact tprod_one_add_ne_zero_of_summable (fun i => by simpa [sub_eq_add_neg] using h.fac hx i)
    (((summable_geometric_of_norm_lt_one h.lt).mul_left x).neg.norm)

private lemma Disk.jnz (h : Disk q) : J q ≠ 0 := h.pnz h.lt

private lemma sg_add (i j : ℤ) : sg (i+j) = sg i * sg j := zpow_add₀ (by norm_num) _ _
private lemma sg_neg (i : ℤ) : sg (-i) = sg i := by
  simp only [sg, zpow_neg, ← inv_zpow, inv_neg, inv_one]
private lemma sg_s (i : ℤ) : sg (i+1) = -sg i := by rw [sg_add]; simp [sg]
private lemma sg_n (i : ℤ) : ‖sg i‖ = 1 := by simp [sg, norm_zpow]

private lemma Disk.geo (h : Disk q) : Summable fun j : ℤ => ‖q‖ ^ |j| := by
  have ht := summable_geometric_of_lt_one (norm_nonneg q) h.lt
  rw [summable_int_iff_summable_nat_and_neg]
  simpa using And.intro ht ht

private lemma Disk.gauss (h : Disk q) (a b c : ℤ) (ha : 0 < a) :
    Summable fun j : ℤ => ‖q‖ ^ (a*j^2+b*j+c) := by
  refine .of_nonneg_of_le (fun j => by exact zpow_nonneg (norm_nonneg _) _)
    (f := fun j => ‖q‖ ^ (c-(|b|+1)^2) * ‖q‖ ^ |j|) (fun j => ?_) (h.geo.mul_left _)
  rw [← zpow_add₀ h.pos.ne']
  apply zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le
  have hh := neg_abs_le (b*j)
  rw [abs_mul] at hh
  nlinarith [sq_abs j, sq_nonneg (|j| - (|b|+1)), sq_nonneg (|b|+1),
    mul_le_mul_of_nonneg_right ha (sq_nonneg j), abs_nonneg j,
    mul_nonneg (abs_nonneg b) (abs_nonneg j)]

-- The reciprocal factorial is zero off the nonnegative half-line.
private def Iq (q : ℂ) (i : ℤ) : ℂ := if 0 ≤ i then (qPoch q q i.toNat)⁻¹ else 0
private def K (q : ℂ) (n : ℕ) (j : ℤ) := Iq q (n+j) * Iq q (n-j)
private def M (q : ℂ) (n : ℕ) (a : ℤ → ℂ) := ∑' j, K q n j * a j

private lemma iNat (q : ℂ) (n : ℕ) : Iq q n = (qPoch q q n)⁻¹ := by simp [Iq]

private lemma Disk.ip (h : Disk q) (i : ℤ) :
    Iq q (i-1) = (1-q^i)*Iq q i := by
  by_cases hi : 0 < i
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = ((n+1 : ℕ) : ℤ) := ⟨(i-1).toNat, by omega⟩
    rw [hn, show ((n+1 : ℕ) : ℤ)-1 = n by omega, iNat, iNat, ps, zpow_natCast, pow_succ']
    have ht := h.fac h.lt n
    field_simp
  by_cases he : i = 0
  · simp [he, Iq]
  simp [Iq, show ¬0 ≤ i by omega, show ¬1 ≤ i by omega]

private lemma Disk.ilim (h : Disk q) :
    Tendsto (fun n : ℕ => Iq q n) atTop (𝓝 (J q)⁻¹) := by
  simp_rw [iNat]
  exact (h.plim q).inv₀ h.jnz

private lemma Disk.ib (h : Disk q) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖Iq q i‖ ≤ B := by
  obtain ⟨B,hB⟩ := h.ilim.norm.bddAbove_range
  refine ⟨B, (norm_nonneg _).trans (hB ⟨0,rfl⟩), fun i => ?_⟩
  by_cases hi : 0 ≤ i
  · exact hB ⟨i.toNat, by simp [hi]⟩
  simpa [Iq,hi] using (norm_nonneg _).trans (hB ⟨0,rfl⟩)

private lemma ks (q : ℂ) (n : ℕ) (a : ℤ → ℂ) : Summable fun j => K q n j * a j := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(n : ℤ)) n)
  intro j hj
  rw [Finset.mem_Icc] at hj
  rcases lt_or_ge j (-(n : ℤ)) with h|h
  · simp [K,Iq,show ¬0 ≤ (n:ℤ)+j by omega]
  simp [K,Iq,show ¬j ≤ (n:ℤ) by omega]

private lemma m0 (q : ℂ) (a : ℤ → ℂ) : M q 0 a = a 0 := by
  unfold M
  rw [tsum_eq_single 0]
  · simp [K,Iq,qPoch]
  intro j hj
  rcases hj.lt_or_gt with h|h
  · simp [K,Iq,h.not_ge]
  simp [K,Iq,h.not_ge]

private lemma kneg (q : ℂ) (n : ℕ) (j : ℤ) : K q n (-j) = K q n j := by
  simp [K,sub_eq_add_neg,mul_comm]

private lemma Disk.kstep (h : Disk q) (n : ℕ) (j : ℤ) :
    K q n j = K q (n+1) j * ((1-q^(n+1)*q^j)*(1-q^(n+1)*q^(-j))) := by
  unfold K
  rw [show (n:ℤ)+j = ((n+1:ℕ):ℤ)+j-1 by omega,
    show (n:ℤ)-j = ((n+1:ℕ):ℤ)-j-1 by omega, h.ip, h.ip,
    sub_eq_add_neg _ j, zpow_add₀ h.nz, zpow_add₀ h.nz, zpow_natCast]
  ring

private lemma Disk.ms (h : Disk q) (n : ℕ) (a : ℤ → ℂ) :
    M q n a = (1+(q^(n+1))^2)*M q (n+1) a - q^(n+1)*
      (M q (n+1) (fun j => q^j*a j) + M q (n+1) (fun j => q^(-j)*a j)) := by
  unfold M
  rw [← (ks ..).tsum_add (ks ..), ← tsum_mul_left, ← tsum_mul_left,
    ← ((ks ..).mul_left _).tsum_sub (((ks ..).add (ks ..)).mul_left _)]
  apply tsum_congr
  intro j
  have ht : q^j*q^(-j) = 1 := by rw [← zpow_add₀ h.nz]; simp
  rw [h.kstep]
  linear_combination K q (n+1) j * (q^(n+1))^2 * a j * ht

private lemma Disk.klim (h : Disk q) (i : ℤ) :
    Tendsto (fun n : ℕ => Iq q (n+i)) atTop (𝓝 (J q)⁻¹) := by
  have ht : Tendsto (fun n : ℕ => ((n:ℤ)+i).toNat) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+i.natAbs)] with n hn using by omega
  refine (h.ilim.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop i.natAbs] with n hn
  simp [show 0 ≤ (n : ℤ)+i by omega]

private lemma Disk.ml (h : Disk q) {a : ℤ → ℂ} (ha : Summable a) :
    Tendsto (fun n => M q n a) atTop (𝓝 ((J q)⁻¹ * (J q)⁻¹ * ∑' j, a j)) := by
  obtain ⟨B,hB,hb⟩ := h.ib
  rw [← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (ha.norm.mul_left (B*B)) (fun j => ?_) ?_
  · simpa only [K,sub_eq_add_neg] using
      (((h.klim j).mul (h.klim (-j))).mul_const (a j))
  exact Eventually.of_forall fun n j => by
    simp only [K,norm_mul]
    gcongr <;> apply hb

private def rect (q : ℂ) (b n : ℕ) :=
  q^(n*(n+b)) * Iq q n * Iq q (↑(n+b : ℕ))

private lemma Disk.inext (h : Disk q) (n : ℕ) :
    (1-q^(n+1))*Iq q (↑(n+1 : ℕ)) = Iq q n := by
  rw [← zpow_natCast, ← h.ip, show ((n+1:ℕ):ℤ)-1 = n by omega]

private lemma Disk.durfee (h : Disk q) (b : ℕ) : ∑' n, rect q b n = (J q)⁻¹ := by
  obtain ⟨B,hB,hb⟩ := h.ib
  have hg := (summable_geometric_of_lt_one (norm_nonneg q) h.lt).mul_right (B*B)
  have bound (d n : ℕ) : ‖rect q d n‖ ≤ ‖q‖^n * (B*B) := by
    simp only [rect,norm_mul,norm_pow,mul_assoc]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) h.lt.le (by
      cases n <;> nlinarith))
      (mul_le_mul (hb _) (hb _) (norm_nonneg _) hB) (by positivity) (by positivity)
  have hs (d) := hg.of_norm_bounded (bound d)
  have step (d : ℕ) : ∑' n, rect q d n = ∑' n, rect q (d+1) n := by
    let g := fun n : ℕ => (1-q^n)*rect q d n
    have gs : Summable g := by
      apply (hg.mul_left 2).of_norm_bounded
      intro n
      rw [show g n = _ from rfl, norm_mul]
      refine mul_le_mul ((norm_sub_le _ _).trans ?_) (bound d n) (norm_nonneg _) (by positivity)
      rw [norm_one,norm_pow]
      linarith [pow_le_one₀ (norm_nonneg q) h.lt.le (n:=n)]
    have key (n : ℕ) : rect q d n - rect q (d+1) n = g n - g (n+1) := by
      have h1 := h.inext n
      have h2 := h.inext (n+d)
      simp only [g,rect, show n+(d+1)=n+d+1 by omega, show n+1+d=n+d+1 by omega,
        show n*(n+d+1) = n*(n+d)+n by ring,
        show (n+1)*(n+d+1) = n*(n+d)+n+(n+d+1) by ring, pow_add]
      rw [← h1, ← h2, pow_add q (n+d) 1, pow_succ]
      ring
    apply sub_eq_zero.mp
    rw [← (hs d).tsum_sub (hs (d+1))]
    simp_rw [key]
    rw [gs.tsum_sub ((summable_nat_add_iff 1).mpr gs), gs.tsum_eq_zero_add]
    simp [g]
  have const (d : ℕ) : ∑' n, rect q d n = ∑' n, rect q 0 n := by
    induction d with
    | zero => rfl
    | succ d ih => exact (step d).symm.trans ih
  have lim : Tendsto (fun d => ∑' n, rect q d n) atTop
      (𝓝 (∑' n : ℕ, if n = 0 then (J q)⁻¹ else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hg (fun n => ?_) (Eventually.of_forall bound)
    by_cases hn : n = 0
    · simpa [hn,rect,Iq,qPoch] using h.ilim
    have ht : Tendsto (fun d : ℕ => n*(n+d)) atTop atTop := by
      apply tendsto_atTop_mono (f := fun d => d) _ tendsto_id
      intro d
      nlinarith [Nat.one_le_iff_ne_zero.mpr hn]
    have hu := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h.lt).comp ht
    simpa [hn,rect,Function.comp_def,add_comm n] using
      (hu.mul_const (Iq q n)).mul (h.ilim.comp (tendsto_add_atTop_nat n))
  rw [const]
  simp_rw [const] at lim
  simpa using tendsto_nhds_unique tendsto_const_nhds lim

private lemma Disk.bailey (h : Disk q) (a : ℤ → ℂ)
    (ha : Summable fun j : ℤ => q^(j^2)*a j) :
    J q * (∑' n : ℕ, q^(n^2)*M q n a) = ∑' j : ℤ, q^(j^2)*a j := by
  let f := fun (j : ℤ) (n : ℕ) => q^(n^2)*(K q n j * a j)
  obtain ⟨B,hB,hb⟩ := h.ib
  have hs : Summable (Function.uncurry f) := by
    have ht := (ha.norm.mul_right (B*B)).mul_of_nonneg
      h.geo (fun i => by dsimp; positivity) (fun i => by dsimp; positivity)
    apply (ht.comp_injective (i := fun p : ℤ × ℕ => (p.1, (p.2:ℤ)-p.1.natAbs))
      (by rintro ⟨i,n⟩ ⟨j,m⟩ e; simp at e; obtain ⟨rfl,e⟩ := e; simp_all)).of_norm_bounded
    rintro ⟨j,n⟩
    simp only [Function.comp_apply,Function.uncurry,f]
    by_cases hj : j.natAbs ≤ n
    · simp only [K,norm_mul,norm_pow,norm_zpow]
      have he : ‖q‖^(n^2) ≤ ‖q‖^(j^2)*‖q‖^|(n:ℤ)-j.natAbs| := by
        rw [← zpow_natCast, ← zpow_add₀ h.pos.ne']
        apply zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le
        rw [Nat.cast_pow]
        rw [abs_of_nonneg (by omega : 0 ≤ (n:ℤ)-j.natAbs), ← sq_abs j, ← Int.natCast_natAbs]
        have hh : (j.natAbs:ℤ) ≤ n := by omega
        rcases eq_or_lt_of_le hh with e|e
        · rw [e]; simp
        nlinarith [show (j.natAbs:ℤ) ≥ 0 by omega, show (j.natAbs:ℤ)+1 ≤ n by omega]
      calc
        _ ≤ (‖q‖^(j^2)*‖q‖^|(n:ℤ)-j.natAbs|) * (B*B*‖a j‖) := by
          exact mul_le_mul he (mul_le_mul_of_nonneg_right
            (mul_le_mul (hb _) (hb _) (norm_nonneg _) hB) (norm_nonneg _)) (by positivity) (by positivity)
        _ = _ := by ring
    · have he : K q n j = 0 := by
        rcases le_total 0 ((n:ℤ)+j) with ht|ht
        · simp [K,Iq,show ¬j ≤ (n:ℤ) by omega]
        simp [K,Iq,show ¬0 ≤ (n:ℤ)+j by omega]
      rw [he,zero_mul,mul_zero,norm_zero]
      positivity
  have row (j : ℤ) : ∑' n, f j n = (J q)⁻¹ * (q^(j^2)*a j) := by
    let m := j.natAbs
    have he : j = m ∨ j = -(m:ℤ) := by dsimp [m]; omega
    have hk (n) : K q n j = K q n m := he.elim (by rintro e; rw [e])
      (by rintro e; rw [e,kneg])
    have hr : Summable (f j) := hs.comp_injective (i := fun n => (j,n)) (by simp [Function.Injective])
    rw [← hr.sum_add_tsum_nat_add m]
    have hz : ∑ i ∈ Finset.range m, f j i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      unfold f
      rw [hk]
      simp [K,Iq,show ¬(m:ℤ) ≤ i by omega]
    rw [hz,zero_add,← h.durfee (2*m),← tsum_mul_right]
    apply tsum_congr
    intro i
    have hj : j^2 = ((m^2:ℕ):ℤ) := by
      rw [Nat.cast_pow,show (m:ℤ)=|j| from Int.natCast_natAbs j,sq_abs]
    unfold f
    rw [hk]
    simp only [K,rect,hj,zpow_natCast,
      show ((i+m:ℕ):ℤ)+(m:ℤ) = ((i+2*m:ℕ):ℤ) by omega,
      show ((i+m:ℕ):ℤ)-(m:ℤ) = i by omega,
      show (i+m)^2 = i*(i+2*m)+m^2 by ring,pow_add]
    ring
  unfold M
  simp_rw [← tsum_mul_left (a := q^(_^2 : ℕ))]
  change J q * (∑' n, ∑' j, f j n) = _
  rw [hs.tsum_comm]
  simp_rw [row]
  rw [tsum_mul_left,mul_inv_cancel_left₀ h.jnz]

private lemma mneg (q : ℂ) (n : ℕ) (a : ℤ → ℂ) : M q n (fun j => a (-j)) = M q n a := by
  unfold M
  rw [← (Equiv.neg ℤ).tsum_eq (fun j => K q n j * a j)]
  simp only [Equiv.neg_apply, kneg]

private lemma Disk.kshift (h : Disk q) (n : ℕ) (j : ℤ) :
    K q n (j+1)*(1-q^n*q^(j+1)) = K q n j*(1-q^n*q^(-j)) := by
  rw [← zpow_natCast, ← zpow_add₀ h.nz, ← zpow_add₀ h.nz]
  unfold K
  rw [mul_right_comm, mul_comm (Iq q ((n:ℤ)+(j+1))), ← h.ip,
    show (n:ℤ)+(j+1)-1 = (n:ℤ)+j by ring, mul_assoc, mul_comm (Iq q ((n:ℤ)-j)),
    ← sub_eq_add_neg, ← h.ip, show (n:ℤ)-(j+1) = (n:ℤ)-j-1 by ring]

private lemma Disk.mshift (h : Disk q) (n : ℕ) (a : ℤ → ℂ) :
    M q n a - q^n*M q n (fun j => q^j*a j) =
      ∑' j : ℤ, K q n j * (1-q^n*q^(-j)) * a (j+1) := by
  unfold M
  rw [← tsum_mul_left, ← (ks ..).tsum_sub ((ks ..).mul_left _),
    ← (Equiv.addRight (1:ℤ)).tsum_eq]
  apply tsum_congr
  intro j
  rw [← h.kshift]
  simp only [Equiv.coe_addRight]
  ring

private lemma Disk.mratio (h : Disk q) {y : ℂ} (xy : x*y = q) (n : ℕ)
    (a : ℤ → ℂ) (ha : ∀ j, a (j+1) = -(x*q^j)*a j) :
    q * (1-y*q^n)*M q (n+1) (fun j => q^j*a j) =
      (q^2*q^n-y)*M q (n+1) a := by
  have e := h.mshift (n+1) a
  have e' : M q (n+1) a - q^(n+1)*M q (n+1) (fun j => q^j*a j) =
      x*q^(n+1)*M q (n+1) a - x*M q (n+1) (fun j => q^j*a j) := by
    rw [e]
    unfold M
    rw [← tsum_mul_left, ← tsum_mul_left, ← ((ks ..).mul_left _).tsum_sub ((ks ..).mul_left _)]
    apply tsum_congr
    intro j
    rw [ha,zpow_neg]
    have := zpow_ne_zero j h.nz
    field_simp
    ring
  rw [pow_succ] at e'
  linear_combination y * e' - (M q (n+1) (fun j => q^j*a j) - q*q^n*M q (n+1) a) * xy

-- The finite triple product follows by the two adjacent moments of K.
private lemma Disk.triple (h : Disk q) {y : ℂ} (xy : x*y = q)
    (a : ℤ → ℂ) (ha : ∀ j, a (j+1) = -(x*q^j)*a j) (h0 : a 0 = 1)
    (hs : Summable a) : ∑' j, a j = J q * P x q * P y q := by
  have rev (j : ℤ) : a (-(j+1)) = -(y*q^j)*a (-j) := by
    have e := ha (-(j+1))
    rw [show -(j+1)+1 = -j by ring, zpow_neg, zpow_add₀ h.nz, zpow_one] at e
    rw [e]
    have := zpow_ne_zero j h.nz
    rw [show y = q/x from (eq_div_iff (left_ne_zero_of_mul (xy ▸ h.nz : x*y ≠ 0))).mpr
      (by rw [mul_comm,xy])]
    have hx : x ≠ 0 := left_ne_zero_of_mul (xy.trans_ne h.nz)
    have := h.nz
    field_simp
  have fin (n : ℕ) : qPoch q q (2*n) * M q n a = qPoch x q n * qPoch y q n := by
    induction n with
    | zero => simp [m0,h0,qPoch]
    | succ n ih =>
      have e := h.mratio xy n a ha
      have d := h.mratio ((mul_comm y x).trans xy) n (fun j => a (-j)) rev
      rw [mneg, show M q (n+1) (fun j => q^j*a (-j)) = M q (n+1) (fun j => q^(-j)*a j) by
        simpa using mneg q (n+1) (fun j => q^(-j)*a j)] at d
      have k := h.ms n a
      rw [pow_succ] at k
      have l : (1-q*(q^n)^2)*(1-q^2*(q^n)^2)*M q (n+1) a =
          (1-x*q^n)*(1-y*q^n)*M q n a := by
        linear_combination -(1-x*q^n)*(1-y*q^n)*k + q^n*(1-x*q^n)*e + q^n*(1-y*q^n)*d +
          ((q^n)^2-q^2*(q^n)^4)*M q (n+1) a * xy
      rw [Nat.mul_succ,ps,ps,ps,ps,pow_succ, pow_mul' q 2 n]
      linear_combination qPoch q q (2*n)*l + (1-x*q^n)*(1-y*q^n)*ih
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ 2*i; omega) tendsto_id
  have hl := tendsto_nhds_unique (((h.plim q).comp ht).mul (h.ml hs))
    (((h.plim x).mul (h.plim y)).congr' (Eventually.of_forall fun n => (fin n).symm))
  change J q * _ = _ at hl
  rw [mul_assoc, ← hl]
  have := h.jnz
  field_simp

private lemma Disk.reflection (h : Disk q) (n : ℕ) (a : ℤ → ℂ)
    (ha : ∀ j : ℤ, q^(-(j+1))*a (-(j+1)) = -(q^j*a j)) :
    M q n (fun j => q^j*a j) = q^n*M q n a := by
  let g := fun j : ℤ => K q n j * (1-q^n*q^(-j)) * (q^j*a j)
  have e : ∑' j, g j = -∑' j, g j := by
    conv_lhs => rw [← (Equiv.subLeft (-1:ℤ)).tsum_eq g]
    rw [← tsum_neg]
    apply tsum_congr
    intro j
    change g (-1-j) = -g j
    rw [show -1-j = -(j+1) by ring]
    unfold g
    rw [ha,kneg,neg_neg,h.kshift]
    ring
  have d : M q n (fun j => q^j*a j) - q^n*M q n a = ∑' j, g j := by
    unfold M
    rw [← tsum_mul_left, ← (ks ..).tsum_sub ((ks ..).mul_left _)]
    apply tsum_congr
    intro j
    unfold g
    rw [zpow_neg]
    have := zpow_ne_zero j h.nz
    field_simp
  linear_combination d + e/2

private def ej (r : ℂ) (j : ℤ) := sg j * r^(j^2-j)

private lemma zp (r : ℂ) (a : ℕ) (j : ℤ) : (r^a)^j = r^((a:ℤ)*j) := by
  rw [zpow_mul,zpow_natCast]

private lemma Disk.em (h : Disk r) (n : ℕ) :
    M (r^2) (n+1) (ej r) = 0 := by
  have g := h.pow (m:=2) (by decide)
  have e := g.reflection (n+1) (ej r) (by
    intro j
    simp only [ej,sg_neg,sg_s,neg_mul,mul_neg,zp]
    simp only [mul_left_comm _ (sg j), ← zpow_add₀ h.nz]
    ring_nf)
  have rev (j : ℤ) : (r^2)^j * ej r j = ej r (-j) := by
    simp only [ej,sg_neg,zp,mul_left_comm _ (sg j),← zpow_add₀ h.nz]
    ring_nf
  simp_rw [rev] at e
  rw [mneg] at e
  exact (mul_eq_zero.mp (show (1-(r^2)^(n+1))*M (r^2) (n+1) (ej r) = 0 by
    linear_combination e)).resolve_left (g.pow (by omega)).ne

private lemma Disk.pair (h : Disk r) (e : ℂ) (a : ℤ → ℂ) (h0 : a 0 = 1)
    (hs : ∀ j : ℤ, (r^2)^(-(j+1))*a (-(j+1)) = -((r^2)^j*a j))
    (ht : ∀ j : ℤ, (r^2)^(-j)*a j + e*a (-j) = (1+e)*ej r j) (n : ℕ) :
    qPoch (-(e*r^2)) (r^2) n * M (r^2) n a = 1 := by
  induction n with
  | zero => simp [m0,h0,qPoch]
  | succ n ih =>
    have g := h.pow (m:=2) (by decide)
    have u : M (r^2) (n+1) (fun j => (r^2)^(-j)*a j) + e*M (r^2) (n+1) a =
        (1+e)*M (r^2) (n+1) (ej r) := by
      rw [← mneg _ _ a]
      unfold M
      rw [← tsum_mul_left, ← tsum_mul_left, ← (ks ..).tsum_add ((ks ..).mul_left _)]
      apply tsum_congr
      intro j
      linear_combination K (r^2) (n+1) j * ht j
    rw [h.em,mul_zero] at u
    rw [g.ms, g.reflection _ a hs, eq_neg_of_add_eq_zero_left u] at ih
    rw [ps]
    linear_combination ih

private def Gs (r : ℂ) (a b j : ℤ) := sg j * r^(a*j^2+b*j)
private def Gu (r : ℂ) (a b j : ℤ) := r^(a*j^2+b*j)

private lemma Disk.gu (h : Disk r) (a b : ℤ) (ha : 0 < a) : Summable (Gu r a b) := by
  apply Summable.of_norm
  simpa [Gu,norm_zpow] using h.gauss a b 0 ha

private lemma Disk.gs (h : Disk r) (a b : ℤ) (ha : 0 < a) : Summable (Gs r a b) := by
  apply Summable.of_norm
  simpa [Gs,norm_zpow,norm_mul,sg_n] using h.gauss a b 0 ha

private lemma Disk.ts (h : Disk r) (a b c : ℕ) (ha : 0 < a) (hc : b+c=2*a) :
    ∑' j, Gs r a ((b:ℤ)-a) j = J (r^(2*a))*P (r^b) (r^(2*a))*P (r^c) (r^(2*a)) := by
  apply (h.pow (by omega : 0 < 2*a)).triple (by rw [← pow_add,hc]) _ _ _
    (h.gs _ _ (by omega))
  · intro j
    rw [Gs,Gs,sg_s,zp,← zpow_natCast r b, ← zpow_add₀ h.nz,neg_mul,neg_mul,
      mul_left_comm _ (sg j),← zpow_add₀ h.nz]
    push_cast
    ring_nf
  simp [Gs,sg]

private lemma Disk.rogers (h : Disk r) : J (r^2)*rrG (r^2) = ∑' j, Gs r 5 1 j := by
  let a := Gs r 3 1
  have ht (j : ℤ) : (r^2)^(j^2)*a j = Gs r 5 1 j := by
    simp only [a,Gs,zp,mul_left_comm _ (sg j),← zpow_add₀ h.nz]
    ring_nf
  have hm := h.pair (-1) a (by simp [a,Gs,sg]) (by
    intro j
    simp only [a,Gs,sg_neg,sg_s,neg_mul,mul_neg,zp,mul_left_comm _ (sg j),← zpow_add₀ h.nz]
    ring_nf) (by
    intro j
    simp only [a,Gs,sg_neg,zp,mul_left_comm _ (sg j),← zpow_add₀ h.nz]
    ring_nf)
  have e := (h.pow (m:=2) (by decide)).bailey a (by simp_rw [ht]; exact h.gs _ _ (by decide))
  simp_rw [ht] at e
  rw [← e]
  unfold rrG
  congr 1
  apply tsum_congr
  intro n
  have hn := hm n
  rw [neg_one_mul,neg_neg] at hn
  rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hn]

private lemma Disk.splitFive (h : Disk r) :
    J (r^2) = J (r^10)*P (r^2) (r^10)*P (r^4) (r^10)*P (r^6) (r^10)*P (r^8) (r^10) := by
  have g := h.pow (m:=10) (by decide)
  have e (n : ℕ) : qPoch (r^2) (r^2) (5*n) = qPoch (r^10) (r^10) n *
      qPoch (r^2) (r^10) n * qPoch (r^4) (r^10) n * qPoch (r^6) (r^10) n *
      qPoch (r^8) (r^10) n := by
    induction n with
    | zero => simp [qPoch]
    | succ n ih =>
      rw [Nat.mul_succ,show 5*n+5 = 5*n+1+1+1+1+1 by omega]
      simp only [ps,ih]
      ring
  have ht : Tendsto (fun n : ℕ => 5*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 5*n; omega) tendsto_id
  exact tendsto_nhds_unique (((h.pow (m:=2) (by decide)).plim (r^2)).comp ht)
    (((((g.plim (r^10)).mul (g.plim (r^2))).mul (g.plim (r^4))).mul
      (g.plim (r^6)) |>.mul (g.plim (r^8))).congr' (Eventually.of_forall fun n => (e n).symm))

open Finset
local notation "qpInf" => P
variable {a b z : ℂ}

private def invFac (q : ℂ) (n : ℕ) : ℂ := (qPoch q q n)⁻¹


private lemma sq_lt (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq (by decide)

private lemma pow_bound (hq : ‖q‖ ≤ 1) (n : ℕ) : ‖q ^ n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hq

private lemma norm_mul_lt_unit (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt ha

private lemma factor_ne (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    1 - a * q ^ n ≠ 0 := by
  have h := norm_mul_lt_unit ha (pow_bound hq.le n)
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at h
  exact lt_irrefl _ h

private lemma poch_ne (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) : qPoch a q n ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => factor_ne ha hq i

private lemma poch_step (a q : ℂ) (n : ℕ) :
    qPoch a q (n + 1) = qPoch a q n * (1 - a * q ^ n) :=
  prod_range_succ _ _

private lemma invFac_step (hq : ‖q‖ < 1) (n : ℕ) :
    (1 - q ^ (n + 1)) * invFac q (n + 1) = invFac q n := by
  unfold invFac
  rw [poch_step, pow_succ', mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (factor_ne hq hq n),
    one_mul]

private lemma qp_prod (a : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => (1 - a * q ^ n) := by
  simpa only [neg_mul, sub_eq_add_neg] using
    multipliable_one_add_of_summable
      ((summable_geometric_of_norm_lt_one hq).mul_left (-a)).norm

private lemma qp_ne (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) : qpInf a q ≠ 0 := by
  have hn : ∀ n : ℕ, 1 + -a * q ^ n ≠ 0 := by
    simpa only [neg_mul, sub_eq_add_neg] using factor_ne ha hq
  simpa only [P, neg_mul, sub_eq_add_neg] using
    tprod_one_add_ne_zero_of_summable hn
      ((summable_geometric_of_norm_lt_one hq).mul_left (-a)).norm

private lemma qp_lim (a : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (qPoch a q) atTop (𝓝 (qpInf a q)) :=
  (qp_prod a hq).hasProd.tendsto_prod_nat

private lemma invFac_lim (hq : ‖q‖ < 1) :
    Tendsto (invFac q) atTop (𝓝 (qpInf q q)⁻¹) :=
  (qp_lim q hq).inv₀ (qp_ne hq hq)

private lemma qp_tail (a : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPoch a q n * qpInf (a * q ^ n) q = qpInf a q := by
  have ht : Multipliable fun i : ℕ => 1 - a * q ^ (i + n) := by
    simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using qp_prod (a * q ^ n) hq
  simpa only [P, qPoch, pow_add, mul_assoc, mul_comm, mul_left_comm] using
    Multipliable.prod_mul_tprod_nat_mul' (f := fun i => 1 - a * q ^ i) (k := n) ht

private lemma qp_sign (a : ℂ) (hq : ‖q‖ < 1) :
    qpInf a q * qpInf (-a) q = qpInf (a ^ 2) (q ^ 2) := by
  unfold P
  rw [← (qp_prod a hq).tprod_mul (qp_prod (-a) hq)]
  apply tprod_congr
  intro i
  rw [← pow_mul, Nat.mul_comm 2 i, pow_mul]
  ring

private lemma qp_pair (a : ℂ) (hq : ‖q‖ < 1) :
    qpInf a q = qpInf a (q ^ 2) * qpInf (a * q) (q ^ 2) := by
  have he : Multipliable fun i : ℕ => 1 - a * q ^ (2 * i) := by
    simpa only [pow_mul] using qp_prod a (sq_lt hq)
  have ho : Multipliable fun i : ℕ => 1 - a * q ^ (2 * i + 1) := by
    simpa only [pow_succ', pow_mul, mul_assoc] using qp_prod (a * q) (sq_lt hq)
  simpa only [P, pow_succ', pow_mul, mul_assoc] using
    (tprod_even_mul_odd (f := fun i => 1 - a * q ^ i) he ho).symm

-- Euler's two expansions, obtained by iterating first-order equations.
private def evalSeries (f : ℕ → ℂ) (x : ℂ) : ℂ := ∑' n, f n * x ^ n

private lemma eval_summable {f : ℕ → ℂ} (hf : Summable f) (ha : ‖a‖ ≤ 1) :
    Summable fun n => f n * a ^ n := by
  apply hf.norm.of_norm_bounded
  intro n
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_bound ha n)

private lemma eval_lim {f : ℕ → ℂ} (hf : Summable f) (hq : ‖q‖ < 1) :
    Tendsto (fun k : ℕ => evalSeries f (q ^ k)) atTop (𝓝 (f 0)) := by
  have h : evalSeries f 0 = f 0 := by
    simp [evalSeries, zero_pow_eq]
  rw [← h]
  unfold evalSeries
  refine tendsto_tsum_of_dominated_convergence hf.norm (fun n => ?_) (.of_forall ?_)
  · exact tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).pow n)
  · intro k n
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_bound (pow_bound hq.le k) n)

private lemma eval_diff {f : ℕ → ℂ} (hf : Summable f) (hq : ‖q‖ < 1)
    (ha : ‖a‖ ≤ 1) (b z : ℂ)
    (hs : ∀ n : ℕ, (1 - q ^ (n + 1)) * f (n + 1) = b * f n * z ^ n) :
    evalSeries f a - evalSeries f (a * q) = b * a * evalSeries f (a * z) := by
  have haq : ‖a * q‖ ≤ 1 := by rw [mul_comm]; exact (norm_mul_lt_unit hq ha).le
  have h₁ := eval_summable hf ha
  have h₂ := eval_summable hf haq
  unfold evalSeries
  rw [← h₁.tsum_sub h₂, (h₁.sub h₂).tsum_eq_zero_add, pow_zero, pow_zero, sub_self, zero_add,
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [mul_pow, mul_pow]
  linear_combination a ^ (n + 1) * hs n

private def geomTerm (q b : ℂ) (k : ℕ) : ℂ := b ^ k * invFac q k

private def squareTerm (q z : ℂ) (n : ℕ) : ℂ := q ^ (n ^ 2) * z ^ n * invFac (q ^ 2) n

private lemma geom_sum (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) : Summable (geomTerm q b) := by
  obtain ⟨C, hC⟩ := (invFac_lim hq).norm.bddAbove_range
  apply ((summable_geometric_of_lt_one (norm_nonneg _) hb).mul_right C).of_norm_bounded
  intro k
  rw [geomTerm, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (hC ⟨k, rfl⟩) (by positivity)

private lemma square_sum (hq : ‖q‖ < 1) (hz : ‖z‖ ≤ 1) : Summable (squareTerm q z) := by
  obtain ⟨C, hC⟩ := (invFac_lim (sq_lt hq)).norm.bddAbove_range
  apply ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_right C).of_norm_bounded
  intro n
  rw [squareTerm, norm_mul, norm_mul, norm_pow]
  refine mul_le_mul ?_ (hC ⟨n, rfl⟩) (norm_nonneg _) (by positivity)
  exact (mul_le_of_le_one_right (by positivity) (pow_bound hz n)).trans
    (pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_self_pow (by decide) n))

private lemma euler_inv (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) :
    ∑' n, geomTerm q b n = (qpInf b q)⁻¹ := by
  have hf := geom_sum hq hb
  have step (k : ℕ) : evalSeries (geomTerm q b) (q ^ k) =
      qPoch b q k * (∑' n, geomTerm q b n) := by
    induction k with
    | zero => simp [evalSeries, qPoch]
    | succ k ih =>
      have h := eval_diff hf hq (pow_bound hq.le k) b 1 (by
        intro n
        simp only [geomTerm, one_pow, mul_one, pow_succ]
        linear_combination b ^ n * b * invFac_step hq n)
      rw [mul_one, ih] at h
      rw [pow_succ, poch_step]
      linear_combination -h
  have h := tendsto_nhds_unique_of_eventuallyEq (eval_lim hf hq)
    ((qp_lim b hq).mul (tendsto_const_nhds (x := ∑' n, geomTerm q b n))) (.of_forall step)
  simp only [geomTerm, invFac, qPoch, range_zero, prod_empty, pow_zero, inv_one, mul_one] at h
  apply mul_left_cancel₀ (qp_ne hb hq)
  rw [mul_inv_cancel₀ (qp_ne hb hq)]
  exact h.symm

private lemma euler_prod (hq : ‖q‖ < 1) (hz : ‖z‖ ≤ 1) :
    ∑' n, squareTerm q z n = qpInf (-(z * q)) (q ^ 2) := by
  have hf := square_sum hq hz
  have hq₂ := sq_lt hq
  have step (k : ℕ) : qPoch (-(z * q)) (q ^ 2) k *
      evalSeries (squareTerm q z) ((q ^ 2) ^ k) = ∑' n, squareTerm q z n := by
    induction k with
    | zero => simp [qPoch, evalSeries]
    | succ k ih =>
      have h := eval_diff hf hq₂ (pow_bound hq₂.le k) (z * q) (q ^ 2) (by
        intro n
        unfold squareTerm
        rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, pow_succ q (n ^ 2 + 2 * n),
          pow_add q (n ^ 2), pow_mul q 2 n, pow_succ z]
        linear_combination q ^ (n ^ 2) * (q ^ 2) ^ n * q * z ^ n * z * invFac_step hq₂ n)
      rw [← ih, pow_succ (q ^ 2) k, poch_step]
      linear_combination -qPoch (-(z * q)) (q ^ 2) k * h
  have h := tendsto_nhds_unique_of_eventuallyEq
    ((qp_lim (-(z * q)) hq₂).mul (eval_lim hf hq₂))
    (tendsto_const_nhds (x := ∑' n, squareTerm q z n)) (.of_forall step)
  simpa [squareTerm, invFac, qPoch] using h.symm

-- Expand the reciprocal tail of (b;q)_{dn}, then sum first over n.
private def transformed (q b z : ℂ) (d k : ℕ) : ℂ :=
  qpInf b q * (geomTerm q b k * qpInf (-(z * q) * q ^ (d * k)) (q ^ 2))

private lemma transform_sum (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) (d : ℕ) :
    HasSum (transformed q b z d)
      (∑' n, squareTerm q z n * qPoch b q (d * n)) := by
  let F (k n : ℕ) := geomTerm q b k * (squareTerm q z n * (q ^ (d * k)) ^ n)
  have hs : Summable (Function.uncurry F) := by
    refine ((geom_sum hq hb).norm.mul_of_nonneg (square_sum hq hz).norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded ?_
    rintro ⟨k, n⟩
    change ‖F k n‖ ≤ ‖geomTerm q b k‖ * ‖squareTerm q z n‖
    unfold F
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (norm_nonneg _) (pow_bound (pow_bound hq.le _) n)) (norm_nonneg _)
  have val : qpInf b q * (∑' k, ∑' n, F k n) =
      ∑' n, squareTerm q z n * qPoch b q (d * n) := by
    rw [← hs.tsum_comm, ← tsum_mul_left]
    apply tsum_congr
    intro n
    have hr := norm_mul_lt_unit hb (pow_bound hq.le (d * n))
    have inner : ∑' k, F k n = squareTerm q z n * (qpInf (b * q ^ (d * n)) q)⁻¹ := by
      rw [← euler_inv hq hr, ← tsum_mul_left]
      apply tsum_congr
      intro k
      unfold F geomTerm
      rw [mul_pow, ← pow_mul, ← pow_mul, show d * k * n = d * n * k by ring]
      ring
    rw [inner, ← qp_tail b hq (d * n)]
    have hn := qp_ne hr hq
    field_simp
  rw [← val]
  refine (hs.prod.hasSum.mul_left (qpInf b q)).congr_fun ?_
  intro k
  change transformed q b z d k = qpInf b q * ∑' n, F k n
  have hz' : ‖z * q ^ (d * k)‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hz (norm_nonneg _) (pow_bound hq.le _)
  unfold transformed F
  rw [show -(z * q) * q ^ (d * k) = -(z * q ^ (d * k) * q) by ring,
    ← euler_prod hq hz', tsum_mul_left]
  congr 2
  apply tsum_congr
  intro n
  unfold squareTerm
  rw [mul_pow]
  ring

private lemma poch_sign (q : ℂ) (n : ℕ) :
    qPoch q q n * qPoch (-q) q n = qPoch (q ^ 2) (q ^ 2) n := by
  unfold qPoch
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_mul, Nat.mul_comm 2 i, pow_mul]
  ring

private lemma poch_pair (q : ℂ) (n : ℕ) :
    qPoch q q (2 * n) = qPoch q (q ^ 2) n * qPoch (q ^ 2) (q ^ 2) n := by
  induction n with
  | zero => simp [qPoch]
  | succ n ih =>
    rw [Nat.mul_succ, poch_step, poch_step q q, ih, poch_step, poch_step (q ^ 2),
      pow_succ q (2 * n), pow_mul]
    ring

private lemma mock_sum (hq : ‖q‖ < 1) :
    HasSum (transformed q q 1 1) (mockF0 q) := by
  have h : mockF0 q = ∑' n, squareTerm q 1 n * qPoch q q (1 * n) := by
    apply tsum_congr
    intro n
    rw [squareTerm, invFac, one_pow, mul_one, one_mul, ← poch_sign]
    have hn := poch_ne hq hq n
    rw [div_eq_mul_inv, mul_inv_rev]
    field_simp
  rw [h]
  exact transform_sum hq hq (by simp) 1

private lemma rogers_sum (hq : ‖q‖ < 1) :
    HasSum (transformed q (-q) 1 1) (rrG q) := by
  have h : rrG q = ∑' n, squareTerm q 1 n * qPoch (-q) q (1 * n) := by
    apply tsum_congr
    intro n
    rw [squareTerm, invFac, one_pow, mul_one, one_mul, ← poch_sign]
    have hn := poch_ne (show ‖-q‖ < 1 by simpa) hq n
    rw [div_eq_mul_inv, mul_inv_rev]
    field_simp
  rw [h]
  exact transform_sum hq (by simpa) (by simp) 1

private lemma phi_sum (hq : ‖q‖ < 1) :
    HasSum (transformed q q (-1) 2) (mockPhi0 (-q)) := by
  have h : mockPhi0 (-q) = ∑' n, squareTerm q (-1) n * qPoch q q (2 * n) := by
    apply tsum_congr
    intro n
    rw [neg_neg, neg_sq, neg_pow, neg_one_pow_congr (m := n ^ 2) (n := n) (by simp [Nat.even_pow]),
      squareTerm, invFac, poch_pair]
    have hn := poch_ne (sq_lt hq) (sq_lt hq) n
    field_simp
  rw [h]
  exact transform_sum hq hq (by simp) 2

private lemma qp_invFac (hq : ‖q‖ < 1) (n : ℕ) :
    qpInf q q * invFac q n = qpInf (q * q ^ n) q := by
  rw [← qp_tail q hq n, invFac, mul_right_comm, mul_inv_cancel₀ (poch_ne hq hq n), one_mul]

private lemma transformed_even (hq : ‖q‖ < 1) (k : ℕ) :
    transformed q q 1 1 (2 * k) = transformed (q ^ 2) (q ^ 2) (-1) 2 k := by
  unfold transformed geomTerm
  simp only [one_mul, neg_neg, neg_mul]
  rw [show q ^ (2 * k) = (q ^ 2) ^ k by rw [pow_mul]]
  have h : qpInf q q * invFac q (2 * k) * qpInf (-(q * (q ^ 2) ^ k)) (q ^ 2) =
      qpInf (q ^ 2) (q ^ 2) * invFac (q ^ 2) k *
        qpInf (q ^ 2 * (q ^ 2) ^ (2 * k)) ((q ^ 2) ^ 2) := by
    rw [qp_invFac hq, qp_invFac (sq_lt hq), pow_mul q 2 k, qp_pair _ hq,
      mul_right_comm, qp_sign _ (sq_lt hq), mul_comm]
    rw [show q * (q ^ 2) ^ k * q = q ^ 2 * (q ^ 2) ^ k by ring,
      show (q * (q ^ 2) ^ k) ^ 2 = q ^ 2 * (q ^ 2) ^ (2 * k) by
        rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]]
  linear_combination (q ^ 2) ^ k * h

private lemma Disk.tu (h : Disk r) (a b c : ℕ) (ha : 0 < a) (hc : b+c=2*a) :
    ∑' j, Gu r a ((b:ℤ)-a) j = J (r^(2*a))*P (-(r^b)) (r^(2*a))*P (-(r^c)) (r^(2*a)) := by
  apply (h.pow (by omega : 0 < 2*a)).triple (by rw [neg_mul_neg,← pow_add,hc]) _ _ _
    (h.gu _ _ (by omega))
  · intro j
    rw [Gu,Gu,zp,← zpow_natCast r b,neg_mul (r^(_ : ℤ)),neg_neg,← zpow_add₀ h.nz,← zpow_add₀ h.nz]
    push_cast
    ring_nf
  simp [Gu]

-- A finite Euler convolution, used first in each row, then on the diagonals.
private def convTerm (q z a : ℂ) (p : ℕ × ℕ) :=
  squareTerm q (-z) p.1 * (geomTerm (q^2) (z*q) p.2 / qPoch (q*a) (q^2) p.2)

private lemma poch_head (x q : ℂ) (n : ℕ) :
    qPoch x q (n+1) = (1-x)*qPoch (x*q) q n := by
  simp [qPoch, prod_range_succ' (fun k => 1-x*q^k), pow_succ', mul_assoc, mul_comm]

private lemma convolution (hq : ‖q‖ < 1) (z : ℂ) (n : ℕ) (ha : ‖a‖ ≤ 1) :
    ∑ p ∈ antidiagonal n, convTerm q z a p =
      q^(2*n^2)*z^n*a^n * invFac (q^2) n / qPoch (q*a) (q^2) n := by
  induction n generalizing a with
  | zero => simp [convTerm,squareTerm,geomTerm,invFac,qPoch]
  | succ n ih =>
    let Q := q^2
    have hQ : ‖Q‖ < 1 := sq_lt hq
    have ha' : ‖a*Q‖ ≤ 1 := by rw [mul_comm]; exact (norm_mul_lt_unit hQ ha).le
    have hb := norm_mul_lt_unit hq ha
    have hc : 1-q*a ≠ 0 := by simpa using factor_ne hb hQ 0
    let R := convTerm q z a
    have step (i j : ℕ) (hij : i+j=n) :
        (1-Q^(i+1))*R (i+1,j) + Q^i*(1-Q^(j+1))*R (i,j+1) =
          q^2*z*a*Q^n/(1-q*a) * convTerm q z (a*Q) (i,j) := by
      have hs : (1-Q^(i+1))*squareTerm q (-z) (i+1) =
          -(q*z*Q^i)*squareTerm q (-z) i := by
        unfold squareTerm
        rw [show (i+1)^2 = i^2 + 2*i + 1 by ring, pow_succ q (i^2+2*i), pow_add q (i^2),
          pow_mul q 2, pow_succ (-z)]
        dsimp [Q]
        linear_combination q^(i^2)*(q^2)^i*q*(-z)^i*(-z)*invFac_step hQ i
      have hg : (1-Q^(j+1))*geomTerm Q (z*q) (j+1) = z*q*geomTerm Q (z*q) j := by
        rw [geomTerm,geomTerm,pow_succ]
        linear_combination (z*q)^j*(z*q)*invFac_step hQ j
      have he := poch_head (q*a) Q j
      rw [mul_assoc] at he
      have hn := poch_ne hb hQ j
      have hf := factor_ne hb hQ j
      have hp := poch_ne (norm_mul_lt_unit hq ha') hQ j
      change (1-Q^(i+1))*(squareTerm q (-z) (i+1)*(geomTerm Q (z*q) j/qPoch (q*a) Q j)) +
        Q^i*(1-Q^(j+1))*(squareTerm q (-z) i*(geomTerm Q (z*q) (j+1)/qPoch (q*a) Q (j+1))) =
        _ * (squareTerm q (-z) i*(geomTerm Q (z*q) j/qPoch (q*(a*Q)) Q j))
      have hg' (c d : ℂ) : Q^i*(1-Q^(j+1)) * (c*(geomTerm Q (z*q) (j+1)/d)) =
          Q^i*c*((z*q*geomTerm Q (z*q) j)/d) := by rw [← hg]; ring
      rw [← mul_assoc,hs,← hij,pow_add Q i j,hg']
      rw [eq_div_iff hc |>.mpr (show qPoch (q*(a*Q)) Q j * (1-q*a) = qPoch (q*a) Q (j+1)
        by rw [mul_comm,he])]
      rw [poch_step]
      field_simp
      ring
    have e : (1-Q^(n+1)) * (∑ p ∈ antidiagonal (n+1), R p) =
        q^2*z*a*Q^n/(1-q*a) * ∑ p ∈ antidiagonal n, convTerm q z (a*Q) p := by
      rw [mul_sum]
      calc
        _ = (∑ p ∈ antidiagonal (n+1), (1-Q^p.1)*R p) +
            ∑ p ∈ antidiagonal (n+1), Q^p.1*(1-Q^p.2)*R p := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun p hp => ?_
          rw [← mem_antidiagonal.mp hp,pow_add]
          ring
        _ = _ := by
          rw [Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ'
            (f := fun p => Q^p.1*(1-Q^p.2)*R p)]
          simp only [pow_zero,sub_self,zero_mul,mul_zero,zero_add]
          rw [← sum_add_distrib,mul_sum]
          exact sum_congr rfl fun p hp => step p.1 p.2 (mem_antidiagonal.mp hp)
    apply mul_left_cancel₀ (show 1-Q^(n+1) ≠ 0 by rw [pow_succ']; exact factor_ne hQ hQ n)
    rw [e,ih ha', poch_head (q*a), mul_assoc q a, ← mul_div_assoc (1-Q^(n+1)),
      mul_left_comm (1-Q^(n+1)), invFac_step hQ n]
    have hn := poch_ne (norm_mul_lt_unit hq ha') hQ n
    dsimp [Q] at *
    field_simp
    ring

private lemma swapEuler {s t u : ℂ} (hs : ‖s‖ < 1) (ht : ‖t‖ < 1)
    (hu : ‖u‖ < 1) (hq : ‖q‖ < 1) (hz : ‖z‖ ≤ 1) :
    HasSum (fun k => geomTerm s t k * P (-(z*q)*u^k) (q^2))
      (∑' n, squareTerm q z n / P (t*u^n) s) ∧
    Summable (fun n => squareTerm q z n / P (t*u^n) s) := by
  let F (k n : ℕ) := geomTerm s t k * (squareTerm q z n * (u^k)^n)
  have hF : Summable (Function.uncurry F) := by
    refine ((geom_sum hs ht).norm.mul_of_nonneg (square_sum hq hz).norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded ?_
    rintro ⟨k,n⟩
    change ‖F k n‖ ≤ ‖geomTerm s t k‖ * ‖squareTerm q z n‖
    simp only [F,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
      (pow_bound (pow_bound hu.le k) n)) (norm_nonneg _)
  have row (k) : ∑' n, F k n = geomTerm s t k * P (-(z*q)*u^k) (q^2) := by
    have hn : ‖z*u^k‖ ≤ 1 := by
      rw [norm_mul]
      exact mul_le_one₀ hz (norm_nonneg _) (pow_bound hu.le _)
    unfold F
    rw [tsum_mul_left, show -(z*q)*u^k = -(z*u^k*q) by ring, ← euler_prod hq hn]
    congr 1
    apply tsum_congr
    intro n
    rw [squareTerm,squareTerm,mul_pow]
    ring
  have col (n) : ∑' k, F k n = squareTerm q z n / P (t*u^n) s := by
    rw [div_eq_mul_inv, ← euler_inv hs (norm_mul_lt_unit ht (pow_bound hu.le n)),
      ← tsum_mul_left]
    apply tsum_congr
    intro k
    simp only [F,geomTerm,mul_pow,← pow_mul,Nat.mul_comm k n]
    ring
  constructor
  · simp_rw [← row,← col]
    rw [hF.tsum_comm]
    exact hF.prod.hasSum
  simp_rw [← col]
  exact hF.prod_symm.prod

private lemma eulerRow (hq : ‖q‖ < 1) (hz : ‖z‖ ≤ 1) :
    ∑' i, squareTerm q (-1) i * qPoch (z*q) (q^2) i =
      P q (q^2) * ∑' m, q^(2*m^2)*z^m * invFac (q^2) m / qPoch q (q^2) m := by
  have ht : ‖z*q‖ < 1 := by rw [mul_comm]; exact norm_mul_lt_unit hq hz
  have h := (swapEuler (sq_lt hq) ht (sq_lt hq) hq (z := -1) (by simp)).1
  simp only [neg_one_mul,neg_neg] at h
  have he (i : ℕ) : squareTerm q (-1) i * qPoch (z*q) (q^2) i =
      P (z*q) (q^2) * (squareTerm q (-1) i / P (z*q*(q^2)^i) (q^2)) := by
    rw [← qp_tail (z*q) (sq_lt hq) i]
    have := qp_ne (norm_mul_lt_unit ht (pow_bound (sq_lt hq).le i)) (sq_lt hq)
    field_simp
  let g (k : ℕ) := geomTerm (q^2) (z*q) k / qPoch q (q^2) k
  have hg : Summable g := by
    have he' (k : ℕ) : g k =
        geomTerm (q^2) (z*q) k * P (q*(q^2)^k) (q^2) / P q (q^2) := by
      unfold g
      rw [← qp_tail q (sq_lt hq) k]
      have := qp_ne (norm_mul_lt_unit hq (pow_bound (sq_lt hq).le k)) (sq_lt hq)
      rw [div_mul_eq_div_div, mul_div_right_comm]
      field_simp
    simp_rw [funext he']
    exact h.summable.div_const _
  have hr (k : ℕ) : geomTerm (q^2) (z*q) k * P (q*(q^2)^k) (q^2) = P q (q^2)*g k := by
    unfold g
    rw [← qp_tail q (sq_lt hq) k]
    have := poch_ne hq (sq_lt hq) k
    field_simp
  simp_rw [he]
  rw [tsum_mul_left,← h.tsum_eq]
  simp_rw [hr]
  have hp := euler_prod hq (z := -z) (by simpa using hz)
  rw [neg_mul,neg_neg] at hp
  rw [tsum_mul_left,mul_left_comm,← hp,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (square_sum hq (by simpa using hz : ‖-z‖ ≤ 1)).norm hg.norm]
  congr 1
  apply tsum_congr
  intro n
  simpa only [convTerm,mul_one,one_pow,g] using convolution hq z n (a := 1) (by simp)

private lemma series_bound (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (hb : ‖b‖ < 1)
    (d : ℕ → ℕ) (hd : ∀ n, n ≤ d n) :
    Summable (fun n => b^(d n) / qPoch a q n) := by
  obtain ⟨C,hC⟩ := ((qp_lim a hq).inv₀ (qp_ne ha hq)).norm.bddAbove_range
  apply ((summable_geometric_of_lt_one (norm_nonneg _) hb).mul_right C).of_norm_bounded
  intro n
  rw [div_eq_mul_inv,norm_mul,norm_pow]
  exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hb.le (hd n))
    (hC ⟨n,rfl⟩) (norm_nonneg _) (by positivity)

private lemma evenExpansion (hq : ‖q‖ < 1) (k : ℕ) :
    P (q*q^k) q + P (-(q*q^k)) q =
      2 * ∑' m, q^(2*m^2)*(q*(q^2)^k)^m*invFac (q^2) m / qPoch q (q^2) m := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq q (by decide : 0 < 2)
  have h : ‖r‖ < 1 := by
    rw [← hr,norm_pow] at hq
    exact lt_of_not_ge fun e => hq.not_ge (one_le_pow₀ e)
  let z := r*q^k
  have hz := (norm_mul_lt_unit h (pow_bound hq.le k)).le
  have hn : ‖-z‖ ≤ 1 := by rw [norm_neg]; exact hz
  have se := (square_sum h hn).hasSum.add (square_sum h hz).hasSum
  rw [euler_prod h hn,euler_prod h hz,neg_mul,neg_neg,
    show z*r = q*q^k by unfold z; rw [← hr]; ring] at se
  have hs := series_bound hq (sq_lt hq) hq (fun n => 2*n^2) (by intro n; nlinarith)
  have ss : Summable (fun m => q^(2*m^2)*(q*(q^2)^k)^m*invFac (q^2) m / qPoch q (q^2) m) := by
    obtain ⟨C,hC⟩ := (invFac_lim (sq_lt hq)).norm.bddAbove_range
    refine (hs.norm.mul_right C).of_norm_bounded fun m => ?_
    rw [show ∀ u v w d : ℂ, u*v*w/d = u/d*v*w by intros; ring, norm_mul,norm_mul]
    exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _)
      (pow_bound (norm_mul_lt_unit hq (pow_bound (sq_lt hq).le k)).le m))
      (hC ⟨m,rfl⟩) (norm_nonneg _) (norm_nonneg _)
  rw [hr] at se
  apply se.unique
  rw [← add_zero (2 * _ )]
  apply HasSum.even_add_odd
  · refine (ss.hasSum.mul_left 2).congr_fun fun m => ?_
    change squareTerm r (-z) (2*m) + squareTerm r z (2*m) = _
    rw [squareTerm,squareTerm,neg_pow,pow_mul (-1:ℂ) 2,neg_one_sq,one_pow,one_mul,hr,invFac,
      poch_pair,invFac,show (2*m)^2 = 2*(2*m^2) by ring,pow_mul r 2,hr,pow_mul z 2,
      show z^2 = q*(q^2)^k by unfold z; rw [mul_pow,hr]; ring]
    ring
  refine hasSum_zero.congr_fun fun m => ?_
  change squareTerm r (-z) (2*m+1) + squareTerm r z (2*m+1) = _
  rw [squareTerm,squareTerm,neg_pow,pow_succ (-1:ℂ),pow_mul (-1:ℂ) 2,neg_one_sq,one_pow]
  ring

private lemma chiRelation (hq : ‖q‖ < 1) :
    mockChi0 q + mockPhi0 (-q) = 2*mockBigF0 q := by
  let Q := q^2
  have hQ := sq_lt hq
  let F (p : ℕ × ℕ) := convTerm q 1 1 p * qPoch Q Q (p.1+p.2)
  have hg : Summable (fun k => geomTerm Q (1*q) k / qPoch (q*1) Q k) := by
    obtain ⟨C,hC⟩ := ((qp_lim q hQ).inv₀ (qp_ne hq hQ)).norm.bddAbove_range
    simp only [one_mul,mul_one]
    refine ((geom_sum hQ hq).norm.mul_right C).of_norm_bounded fun k => ?_
    rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul_of_nonneg_left (hC ⟨k,rfl⟩) (norm_nonneg _)
  have hs : Summable F := by
    obtain ⟨C,hC⟩ := (qp_lim Q hQ).norm.bddAbove_range
    have hv := summable_mul_of_summable_norm (square_sum hq (show ‖-(1:ℂ)‖ ≤ 1 by simp)).norm hg.norm
    refine (hv.norm.mul_right C).of_norm_bounded fun p => ?_
    rw [show F p = _ from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_left (hC ⟨p.1+p.2,rfl⟩) (norm_nonneg _)
  have diag : ∑' p, F p = mockBigF0 q := by
    have h := (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.mpr hs
    rw [← HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F]
    refine (h.tsum_sigma' (fun n => (hasSum_fintype _).summable)).trans ?_
    apply tsum_congr
    intro n
    change (∑' p : ↥(antidiagonal n), F p.val) = _
    rw [tsum_fintype]
    refine (sum_finset_coe F (antidiagonal n)).trans ?_
    calc
      _ = (∑ p ∈ antidiagonal n, convTerm q 1 1 p) * qPoch Q Q n := by
        rw [sum_mul]
        exact sum_congr rfl fun p hp => by rw [← mem_antidiagonal.mp hp]
      _ = _ := by
        rw [convolution hq 1 n (a:=1) (by simp),one_pow,mul_one,mul_one,mul_one,invFac]
        have := poch_ne hQ hQ n
        dsimp [Q]
        field_simp
  let v (k : ℕ) := q^k / qPoch (q^(k+1)) q k
  have row (k : ℕ) : v k + transformed q q (-1) 2 k = 2 * ∑' i, F (i,k) := by
    let z := q*Q^k
    have hz := norm_mul_lt_unit hq (pow_bound hQ.le k)
    have he (i : ℕ) : F (i,k) = q^k / qPoch q Q k *
        (squareTerm q (-1) i * qPoch (z*q) Q i) := by
      have ht : qPoch Q Q (i+k) = qPoch Q Q k * qPoch (z*q) Q i := by
        rw [Nat.add_comm,qPoch,prod_range_add]
        congr 1
        apply prod_congr rfl
        intro j _
        rw [pow_add]
        dsimp only [z,Q]
        ring
      simp only [F,convTerm,geomTerm,invFac,one_mul,mul_one,ht]
      have := poch_ne hQ hQ k
      dsimp [Q]
      field_simp
    simp_rw [he]
    rw [tsum_mul_left,eulerRow hq hz.le,← qp_tail q hQ k]
    have ht : v k = q^k * P z Q * P (-(q*q^k)) q := by
      have heq : qPoch (q^(k+1)) q k * P (q*q^(2*k)) q = P (q*q^k) q := by
        rw [pow_succ',← qp_tail (q*q^k) hq k, two_mul,pow_add,mul_assoc]
      have hp : P (q*q^(2*k)) q = P z Q * P ((q*q^k)^2) Q := by
        rw [qp_pair _ hq,pow_mul q 2 k]
        dsimp [Q,z]
        ring
      have hn := qp_ne (norm_mul_lt_unit hq (pow_bound hq.le k)) hq
      have hd := poch_ne (show ‖q^(k+1)‖ < 1 by
        rw [pow_succ']; exact norm_mul_lt_unit hq (pow_bound hq.le k)) hq k
      rw [hp,← qp_sign _ hq] at heq
      unfold v
      apply mul_right_cancel₀ hn
      rw [div_mul_eq_mul_div,div_eq_iff hd]
      linear_combination -q^k * heq
    have hp : transformed q q (-1) 2 k = q^k * P z Q * P (q*q^k) q := by
      simp only [transformed,geomTerm,neg_one_mul,neg_neg,pow_mul q 2 k]
      rw [← qp_invFac hq k]
      unfold z Q
      ring
    rw [ht,hp]
    have hd := poch_ne hq hQ k
    have cancel (u v w : ℂ) : 2*(u/qPoch q Q k*(qPoch q Q k*v*w)) = u*v*(2*w) := by
      dsimp only [Q]
      field_simp
    rw [cancel]
    linear_combination q^k * P z Q * evenExpansion hq k
  have hu := hs.prod_symm.prod.hasSum.mul_left 2
  have heq : ∑' k, ∑' i, F (i,k) = mockBigF0 q :=
    hs.prod_symm.tsum_prod.symm.trans ((Equiv.prodComm ℕ ℕ).tsum_eq F |>.trans diag)
  change HasSum (fun k => 2*∑' i, F (i,k)) (2*∑' k, ∑' i, F (i,k)) at hu
  rw [heq] at hu
  have hv : HasSum v (2*mockBigF0 q - mockPhi0 (-q)) :=
    (hu.sub (phi_sum hq)).congr_fun fun k => by linear_combination row k
  exact eq_sub_iff_add_eq.mp hv.tsum_eq

private lemma Disk.neg (h : Disk q) : Disk (-q) := ⟨neg_ne_zero.mpr h.nz,by simpa using h.lt⟩

private lemma Disk.root (h : Disk q) : ∃ r : ℂ, Disk r ∧ r^2=q := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq q (by decide : 0 < 2)
  have hu := h.lt
  rw [← hr,norm_pow] at hu
  exact ⟨r,⟨fun e => h.nz (by rw [← hr,e]; norm_num),
    lt_of_not_ge fun e => hu.not_ge (one_le_pow₀ e)⟩,hr⟩

private lemma phiTerms (q : ℂ) :
    thetaPhi (-q) = ∑' j, Gs q 1 0 j := by
  apply tsum_congr
  intro j
  rw [neg_pow,← zpow_natCast (-1:ℂ),← zpow_natCast q,Nat.cast_pow,Int.natCast_natAbs,
    sq_abs,Gs,zero_mul,add_zero,one_mul,sg]
  congr 1
  rw [sq,← Int.cast_negOnePow,Int.negOnePow_mul_self,Int.cast_negOnePow]

private lemma Disk.phiProd (h : Disk q) : thetaPhi (-q) = J (q^2) * P q (q^2)^2 := by
  rw [phiTerms]
  simpa [sq,mul_assoc] using h.ts 1 1 1 (by decide) (by decide)

private lemma theta_quotient (hq : ‖q‖ < 1) : thetaPhi (-q)*P (-q) q = P q q := by
  by_cases e : q=0
  · subst q
    have ht : thetaPhi 0 = 1 := by
      unfold thetaPhi
      rw [tsum_eq_single 0]
      · simp
      exact fun n hn => zero_pow (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn))
    rw [neg_zero,ht,one_mul]
  have h := Disk.phiProd ⟨e,hq⟩
  have u := qp_pair q hq
  rw [← sq] at u
  apply mul_right_cancel₀ (qp_ne hq hq)
  rw [mul_assoc,mul_comm (P (-q) q),qp_sign _ hq,h,u,J]
  ring

private lemma firstParity (q : ℂ) (hq : ‖q‖ < 1) :
    mockF0 q - 2 * mockPhi0 (-(q ^ 2)) = -(thetaPhi (-q) * rrG q) := by
  let F (k : ℕ) := transformed q q 1 1 k + thetaPhi (-q) * transformed q (-q) 1 1 k
  have hF : HasSum F (mockF0 q + thetaPhi (-q) * rrG q) :=
    (mock_sum hq).add ((rogers_sum hq).mul_left _)
  have parity (k : ℕ) : F k = (1 + (-1) ^ k) * transformed q q 1 1 k := by
    unfold F transformed geomTerm
    rw [← mul_assoc (thetaPhi (-q)), theta_quotient hq, neg_pow q k]
    ring
  have h : HasSum F (2 * mockPhi0 (-(q ^ 2)) + 0) := by
    apply HasSum.even_add_odd
    · refine ((phi_sum (sq_lt hq)).mul_left 2).congr_fun fun k => ?_
      rw [parity, pow_mul (-1 : ℂ) 2 k, neg_one_sq, one_pow, transformed_even hq]
      ring
    · refine hasSum_zero.congr_fun fun k => ?_
      rw [parity, pow_succ (-1 : ℂ), pow_mul (-1 : ℂ) 2 k, neg_one_sq, one_pow]
      ring
  linear_combination hF.unique h

private def psiRow (q : ℂ) (k : ℕ) :=
  q*(q^2)^k * P ((q^2)^2*((q^2)^2)^k) ((q^2)^2) * P (-(q*q^2)*(q^2)^k) (q^2)

private lemma Disk.psiRows (h : Disk q) : HasSum (psiRow q) (mockPsi0 q) := by
  obtain ⟨r,hr,e⟩ := h.root
  have u := (swapEuler (sq_lt h.lt) (sq_lt h.lt) (sq_lt h.lt) hr.lt
    (hr.pow (m:=3) (by decide)).lt.le).1
  have eq : r^3*r = q^2 := by rw [← e]; ring
  rw [eq,e] at u
  have val : mockPsi0 q =
      q*P (q^2) (q^2)*(∑' n, squareTerm r (r^3) n / P (q^2*(q^2)^n) (q^2)) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    have ne := qp_ne (norm_mul_lt_unit (sq_lt h.lt) (pow_bound (sq_lt h.lt).le n)) (sq_lt h.lt)
    have nd := poch_ne h.lt h.lt n
    have pow : q^((n+1)*(n+2)/2) = q*r^(n^2)*(r^3)^n := by
      rw [← e,← pow_mul,← pow_mul,← pow_add,← pow_add]
      congr 1
      have hd : 2 ∣ (n+1)*(n+2) := Nat.two_dvd_mul_add_one (n+1)
      rw [Nat.mul_div_cancel' hd]
      ring
    rw [squareTerm,invFac,e,← qp_tail (q^2) (sq_lt h.lt) n,← poch_sign,pow]
    field_simp
  rw [val]
  refine (u.mul_left _).congr_fun fun k => ?_
  have a := qp_pair (-(q^2)*(q^2)^k) h.lt
  rw [show -(q^2)*(q^2)^k*q = -(q*q^2)*(q^2)^k by ring] at a
  have b := qp_sign (q^2*(q^2)^k) (sq_lt h.lt)
  rw [show (q^2*(q^2)^k)^2 = (q^2)^2*((q^2)^2)^k by ring,← neg_mul,
    ← qp_invFac (sq_lt h.lt) k] at b
  dsimp only [psiRow,geomTerm]
  rw [a,← b]
  ring

private lemma oddRow (hq : ‖q‖ < 1) (k : ℕ) :
    transformed q q 1 1 (2*k+1) = -psiRow (-q) k := by
  unfold transformed geomTerm psiRow
  simp only [one_mul,neg_sq,neg_mul,neg_neg]
  have a := qp_pair (q*q^(2*k+1)) hq
  rw [← qp_invFac hq (2*k+1),show q*q^(2*k+1) = q^2*(q^2)^k by ring,
    show q^2*(q^2)^k*q = q*q^2*(q^2)^k by ring] at a
  have b := qp_sign (q^2*(q^2)^k) (sq_lt hq)
  rw [show (q^2*(q^2)^k)^2 = (q^2)^2*((q^2)^2)^k by ring] at b
  rw [← b,show q*q^(2*k+1)=q^2*(q^2)^k by ring]
  linear_combination q^(2*k+1)*P (-(q^2*(q^2)^k)) (q^2)*a

private lemma Disk.secondParity (h : Disk q) :
    mockPsi0 q + mockPhi0 (-(q^2)) = thetaPhi q * rrG (-q) := by
  have a := firstParity (-q) h.neg.lt
  rw [neg_neg,neg_sq] at a
  have s : HasSum (transformed (-q) (-q) 1 1) (mockPhi0 (-(q^2)) + -mockPsi0 q) := by
    apply HasSum.even_add_odd
    · refine (phi_sum (sq_lt h.lt)).congr_fun fun k => ?_
      rw [transformed_even h.neg.lt,neg_sq]
    refine h.psiRows.neg.congr_fun fun k => ?_
    rw [oddRow h.neg.lt,neg_neg]
  linear_combination (mock_sum h.neg.lt).unique s - a

private def psiCol (q : ℂ) (n : ℕ) :=
  q*P ((q^2)^2) ((q^2)^2) * (squareTerm q (q^2) n / P (q^2*(q^2)^n) ((q^2)^2))

private lemma Disk.psiCols (h : Disk q) : HasSum (psiCol q) (mockPsi0 q) := by
  have hu := swapEuler (sq_lt (sq_lt h.lt)) (sq_lt h.lt) (sq_lt h.lt) h.lt (sq_lt h.lt).le
  have he := hu.1.mul_left (q*P ((q^2)^2) ((q^2)^2))
  have hval : HasSum (psiRow q) (∑' n, psiCol q n) := by
    unfold psiCol
    rw [tsum_mul_left]
    refine he.congr_fun fun k => ?_
    dsimp only [psiRow,geomTerm]
    rw [← qp_invFac (sq_lt (sq_lt h.lt)) k,mul_comm (q^2) q]
    ring
  rw [← hval.unique h.psiRows]
  exact (hu.2.mul_left _).hasSum

private lemma Disk.bigParity (h : Disk q) :
    mockPsi0 q + mockPsi0 (-q) = 2*(mockBigF0 (q^2)-1) := by
  let f (n : ℕ) := (q^2)^(2*n^2) / qPoch (q^2) ((q^2)^2) n
  have hf : Summable f := series_bound (sq_lt h.lt) (sq_lt (sq_lt h.lt)) (sq_lt h.lt)
    (fun n => 2*n^2) (by intro n; nlinarith)
  have hn : HasSum (fun k => f (k+1)) (mockBigF0 (q^2)-1) := by
    rw [hasSum_nat_add_iff 1, sum_range_one, show f 0=1 by simp [f,qPoch],sub_add_cancel]
    exact hf.hasSum
  have e (n : ℕ) : psiCol (-q) n = -((-1)^n)*psiCol q n := by
    unfold psiCol squareTerm
    rw [neg_sq,neg_pow,neg_one_pow_congr (m := n^2) (n:=n) (by simp [Nat.even_pow])]
    ring
  have o (k : ℕ) : psiCol q (2*k+1) = f (k+1) := by
    unfold psiCol f squareTerm invFac
    rw [show q^2*(q^2)^(2*k+1) = (q^2)^2*((q^2)^2)^k by ring,
      ← qp_tail ((q^2)^2) (sq_lt (sq_lt h.lt)) k,ps (q^2) (q^2),poch_pair,ps (q^2) ((q^2)^2),
      pow_mul (q^2) 2 k]
    have hn := qp_ne (norm_mul_lt_unit (sq_lt (sq_lt h.lt))
      (pow_bound (sq_lt (sq_lt h.lt)).le k)) (sq_lt (sq_lt h.lt))
    have hp := poch_ne (sq_lt (sq_lt h.lt)) (sq_lt (sq_lt h.lt)) k
    have reduce (a b c d e f : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
        q*(a*b)*(c*d*(e*a*f)⁻¹/b) = q*c*d/(e*f) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      calc
        _ = q*c*d*(f⁻¹*e⁻¹)*(a*a⁻¹)*(b*b⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ ha,mul_inv_cancel₀ hb]; ring
    rw [reduce _ _ _ _ _ _ hp hn]
    ring
  apply (h.psiCols.add h.neg.psiCols).unique
  rw [← zero_add (2*_)]
  apply HasSum.even_add_odd
  · refine hasSum_zero.congr_fun fun k => ?_
    rw [e,pow_mul (-1:ℂ) 2,neg_one_sq,one_pow]
    ring
  refine (hn.mul_left 2).congr_fun fun k => ?_
  rw [e,pow_succ (-1:ℂ),pow_mul (-1:ℂ) 2,neg_one_sq,one_pow,o]
  ring

-- The other Rogers--Ramanujan series uses the first moment of the same pair.
private lemma Disk.rogersH (h : Disk r) : J (r^2)*rrH (r^2) = ∑' j, Gs r 5 3 j := by
  let a := Gs r 3 1
  have g := h.pow (m:=2) (by decide)
  have hs (j : ℤ) : (r^2)^(-(j+1))*a (-(j+1)) = -((r^2)^j*a j) := by
    simp only [a,Gs,sg_neg,sg_s,neg_mul,mul_neg,zp,mul_left_comm _ (sg j),← zpow_add₀ h.nz]
    ring_nf
  have hm := h.pair (-1) a (by simp [a,Gs,sg]) hs (by
    intro j
    simp only [a,Gs,sg_neg,zp,mul_left_comm _ (sg j),← zpow_add₀ h.nz]
    ring_nf)
  have ht (j : ℤ) : (r^2)^(j^2)*((r^2)^j*a j) = Gs r 5 3 j := by
    simp only [a,Gs,zp,mul_left_comm _ (sg j),← zpow_add₀ h.nz]
    ring_nf
  have e := g.bailey (fun j => (r^2)^j*a j) (by simp_rw [ht]; exact h.gs _ _ (by decide))
  simp_rw [ht] at e
  rw [← e]
  unfold rrH
  congr 1
  apply tsum_congr
  intro n
  have hn := hm n
  rw [neg_one_mul,neg_neg] at hn
  rw [div_eq_mul_inv,inv_eq_of_mul_eq_one_right hn,g.reflection n a hs,pow_add,mul_assoc]

private def R (q : ℂ) := P q (q^5)*P (q^4) (q^5)
private def S (q : ℂ) := P (q^2) (q^5)*P (q^3) (q^5)
private def U (q : ℂ) := P q (q^10)*P (q^9) (q^10)
private def W (q : ℂ) := P (q^3) (q^10)*P (q^7) (q^10)
private def Y (q : ℂ) := P (q^5) (q^10)
private def Z (q : ℂ) := J (q^10)

private lemma Disk.rnz (h : Disk q) : R q ≠ 0 :=
  mul_ne_zero ((h.pow (by decide : 0<5)).pnz h.lt)
    ((h.pow (by decide : 0<5)).pnz (h.pow (by decide)).lt)
private lemma Disk.snz (h : Disk q) : S q ≠ 0 :=
  mul_ne_zero ((h.pow (by decide : 0<5)).pnz (h.pow (by decide)).lt)
    ((h.pow (by decide : 0<5)).pnz (h.pow (by decide)).lt)
private lemma Disk.unz (h : Disk q) : U q ≠ 0 :=
  mul_ne_zero ((h.pow (by decide : 0<10)).pnz h.lt)
    ((h.pow (by decide : 0<10)).pnz (h.pow (by decide)).lt)
private lemma Disk.wnz (h : Disk q) : W q ≠ 0 :=
  mul_ne_zero ((h.pow (by decide : 0<10)).pnz (h.pow (by decide)).lt)
    ((h.pow (by decide : 0<10)).pnz (h.pow (by decide)).lt)
private lemma Disk.znz (h : Disk q) : Z q ≠ 0 := (h.pow (by decide : 0<10)).jnz

private lemma Disk.five (h : Disk q) : J q = J (q^5)*R q*S q := by
  obtain ⟨r,hr,rfl⟩ := h.root
  rw [hr.splitFive,R,S]
  ring

private lemma Disk.rr (h : Disk q) : rrG q = 1/R q ∧ rrH q = 1/S q := by
  have g : J q * rrG q = J (q^5)*S q ∧ J q * rrH q = J (q^5)*R q := by
    obtain ⟨r,hr,rfl⟩ := h.root
    rw [hr.rogers,hr.rogersH]
    have a : ∑' j, Gs r 5 1 j = J (r^10)*P (r^6) (r^10)*P (r^4) (r^10) := by
      simpa using hr.ts 5 6 4 (by decide) (by decide)
    have b : ∑' j, Gs r 5 3 j = J (r^10)*P (r^8) (r^10)*P (r^2) (r^10) := by
      simpa using hr.ts 5 8 2 (by decide) (by decide)
    rw [a,b,R,S]
    constructor <;> ring
  constructor
  · apply mul_left_cancel₀ h.jnz
    rw [g.1,h.five]
    have := h.rnz
    field_simp
  apply mul_left_cancel₀ h.jnz
  rw [g.2,h.five]
  have := h.snz
  field_simp

private lemma Disk.two (h : Disk q) : J q = P q (q^2)*J (q^2) := by
  simpa only [J,← sq] using qp_pair q h.lt

private lemma Disk.psiProd (h : Disk q) : thetaPsi q = J (q^2)^2/J q := by
  have he (k : ℕ) : q^((2*k)*(2*k+1)/2) = Gu q 2 1 k := by
    rw [show 2*k*(2*k+1)/2 = 2*k^2+k by
      rw [show 2*k*(2*k+1)=(2*k^2+k)*2 by ring,Nat.mul_div_cancel _ (by decide)]]
    rw [Gu,← zpow_natCast]; push_cast; ring_nf
  have ho (k : ℕ) : q^((2*k+1)*(2*k+1+1)/2) = Gu q 2 1 (-(↑k+1)) := by
    rw [show (2*k+1)*(2*k+1+1)/2 = 2*k^2+3*k+1 by
      rw [show (2*k+1)*(2*k+1+1)=(2*k^2+3*k+1)*2 by ring,Nat.mul_div_cancel _ (by decide)]]
    rw [Gu,← zpow_natCast]; push_cast; ring_nf
  have hu := h.gu 2 1 (by decide)
  have ha := hu.comp_injective (i := fun k : ℕ => (k:ℤ)) (by simp [Function.Injective])
  have hb := hu.comp_injective (i := fun k : ℕ => -((k:ℤ)+1)) (by simp [Function.Injective])
  have hsum : thetaPsi q = ∑' i, Gu q 2 1 i := by
    have hu' := (HasSum.of_nat_of_neg_add_one (f := Gu q 2 1) ha.hasSum hb.hasSum).tsum_eq
    rw [hu']
    exact (HasSum.even_add_odd (f := fun n : ℕ => q^(n*(n+1)/2))
      (ha.hasSum.congr_fun he) (hb.hasSum.congr_fun ho)).tsum_eq
  have hp : ∑' i, Gu q 2 1 i = J (q^4)*P (-(q^3)) (q^4)*P (-q) (q^4) := by
    simpa using h.tu 2 3 1 (by decide) (by decide)
  rw [hsum,hp,eq_div_iff h.jnz,h.two]
  have hs := qp_sign q (sq_lt h.lt)
  have ht := qp_pair (-q) (sq_lt h.lt)
  have hf := (h.pow (by decide : 0<2)).two
  rw [show (q^2)^2=q^4 by ring] at hs ht hf
  rw [show -q*q^2= -(q^3) by ring] at ht
  rw [ht] at hs
  rw [hf,← hs]
  ring

private lemma Disk.ramProd (h : Disk q) :
    ramanujanTheta (-(q^9)) (-q) = Z q*U q := by
  have ht : ramanujanTheta (-(q^9)) (-q) = ∑' j, Gs q 5 4 j := by
    apply tsum_congr
    intro j
    let a := j*(j+1)/2
    let b := j*(j-1)/2
    have ea : 2*a = j*(j+1) := Int.mul_ediv_cancel' (Int.two_dvd_mul_add_one j)
    have eb : 2*b = j*(j-1) := Int.mul_ediv_cancel' (by
      simpa [mul_comm] using Int.two_dvd_mul_add_one (j-1))
    have na : 0 ≤ a := by rcases le_or_gt 0 j with hj|hj <;> nlinarith
    have nb : 0 ≤ b := by rcases le_or_gt j 0 with hj|hj <;> nlinarith
    rw [← zpow_natCast (-(q^9)),← zpow_natCast (-q),Int.toNat_of_nonneg na,Int.toNat_of_nonneg nb,
      show -(q^9)=(-1)*q^9 by ring,show -q=(-1)*q by ring,mul_zpow,mul_zpow,zp,
      mul_mul_mul_comm,← zpow_add₀ h.nz,← zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),
      show a+b=j*j by nlinarith,← Int.cast_negOnePow,Int.negOnePow_mul_self,
      Int.cast_negOnePow,Gs,sg,show (9:ℕ)*(a:ℤ)+b=5*j^2+4*j by push_cast; nlinarith]
  have he : ∑' j, Gs q 5 4 j = J (q^10)*P (q^9) (q^10)*P q (q^10) := by
    simpa using h.ts 5 9 1 (by decide) (by decide)
  rw [ht,he,Z,U]
  ring

-- Two cosets of the index-two sublattice i ≡ j (mod 2).
private def parityGrid : ((ℤ × ℤ) ⊕ (ℤ × ℤ)) ≃ (ℤ × ℤ) where
  toFun := Sum.elim (fun p => (p.1+p.2,p.1-p.2)) (fun p => (p.1+p.2+1,p.1-p.2))
  invFun := fun p => if (p.1+p.2)%2=0 then Sum.inl ((p.1+p.2)/2,(p.1-p.2)/2)
                     else Sum.inr ((p.1+p.2)/2,(p.1-p.2)/2)
  left_inv := by
    rintro (⟨u,v⟩|⟨u,v⟩) <;> simp only [Sum.elim_inl,Sum.elim_inr]
    · erw [if_pos (show (u+v+(u-v))%2=0 by omega)]
      congr 2 <;> omega
    erw [if_neg (show ¬ (u+v+1+(u-v))%2=0 by omega)]
    congr 2 <;> omega
  right_inv := by
    rintro ⟨i,j⟩
    dsimp only
    split <;> simp only [Sum.elim_inl,Sum.elim_inr,Prod.mk.injEq] <;> omega

private lemma lattice {f g a b c d : ℤ → ℂ} {z : ℂ}
    (hf : Summable f) (hg : Summable g) (ha : Summable a) (hb : Summable b)
    (hc : Summable c) (hd : Summable d)
    (he : ∀ u v, f (u+v)*g (u-v) = a u*b v)
    (ho : ∀ u v, f (u+v+1)*g (u-v) = z*(c u*d v)) :
    (∑' i, f i)*(∑' j, g j) =
      (∑' u, a u)*(∑' v, b v) + z*((∑' u, c u)*(∑' v, d v)) := by
  apply hf.hasSum.mul_eq hg.hasSum
  apply parityGrid.hasSum_iff.mp
  apply HasSum.sum
  · have hs := summable_mul_of_summable_norm ha.norm hb.norm
    rw [ha.tsum_mul_tsum hb hs]
    exact hs.hasSum.congr_fun fun p => he p.1 p.2
  have hs := summable_mul_of_summable_norm hc.norm hd.norm
  rw [hc.tsum_mul_tsum hd hs]
  exact (hs.hasSum.mul_left z).congr_fun fun p => ho p.1 p.2

private def ts (r : ℂ) (m a : ℤ) := ∑' i, Gs r m a i
private def tu (r : ℂ) (m a : ℤ) := ∑' i, Gu r m a i

private lemma mixed (h : Disk r) (m a b : ℤ) (hm : 0 < m) :
    tu r m a * ts r m b =
      ts r (2*m) (a+b) * ts r (2*m) (a-b) +
      r^(m+a) * (ts r (2*m) (2*m+a+b) * ts r (2*m) (2*m+a-b)) ∧
    ts r m a * tu r m b =
      ts r (2*m) (a+b) * ts r (2*m) (a-b) -
      r^(m+a) * (ts r (2*m) (2*m+a+b) * ts r (2*m) (2*m+a-b)) := by
  have hm' : 0<2*m := by omega
  constructor
  · refine lattice (h.gu _ _ hm) (h.gs _ _ hm) (h.gs _ _ hm') (h.gs _ _ hm')
      (h.gs _ _ hm') (h.gs _ _ hm') ?_ ?_ <;> intro u v <;>
      simp only [Gu,Gs,sub_eq_add_neg,sg_add,sg_neg,mul_mul_mul_comm (sg u) _ (sg v),
        mul_left_comm _ (sg u * sg v),← zpow_add₀ h.nz] <;> ring_nf
  rw [sub_eq_add_neg,← neg_mul]
  refine lattice (h.gs _ _ hm) (h.gu _ _ hm) (h.gs _ _ hm') (h.gs _ _ hm')
    (h.gs _ _ hm') (h.gs _ _ hm') ?_ ?_ <;> intro u v <;>
    simp only [Gu,Gs,sg_add,show sg 1 = -1 by simp [sg],mul_neg_one,neg_mul,mul_mul_mul_comm (sg u) _ (sg v),
      mul_left_comm _ (sg u * sg v),mul_assoc (sg u * sg v),← zpow_add₀ h.nz] <;> ring_nf

private lemma squareTheta (h : Disk r) :
    ts r 5 (-1) * ts r 5 (-1) =
      tu r 10 (-2)*tu r 10 0 - r^(4:ℕ)*(tu r 10 8*tu r 10 10) := by
  have hsg (i : ℤ) : sg i ^ 2 = 1 := by
    rw [sq,← sg_add,sg,← two_mul,zpow_mul]; simp
  rw [sub_eq_add_neg,← neg_mul]
  refine lattice (h.gs _ _ (by decide)) (h.gs _ _ (by decide))
    (h.gu _ _ (by decide)) (h.gu _ _ (by decide)) (h.gu _ _ (by decide))
    (h.gu _ _ (by decide)) ?_ ?_ <;> intro u v <;>
    rw [Gs,Gs,mul_mul_mul_comm] <;>
    simp only [Gu,sub_eq_add_neg,sg_add,sg_neg,neg_mul,
      ← zpow_natCast r 4,← zpow_add₀ h.nz] <;> ring_nf <;>
    simp only [hsg,show sg 1 = -1 by simp [sg],one_mul,neg_one_mul]

private lemma Disk.Rsplit (h : Disk q) : R q = U q*S (q^2) := by
  unfold R
  rw [qp_pair q (h.pow (by decide : 0<5)).lt,qp_pair (q^4) (h.pow (by decide : 0<5)).lt,U,S]
  ring

private lemma Disk.Ssplit (h : Disk q) : S q = R (q^2)*W q := by
  unfold S
  rw [qp_pair (q^2) (h.pow (by decide : 0<5)).lt,qp_pair (q^3) (h.pow (by decide : 0<5)).lt,R,W]
  ring

private lemma Disk.Ysplit (h : Disk q) : J (q^5) = Y q*Z q := by
  rw [(h.pow (by decide : 0<5)).two,Y,Z]
  ring

private lemma Disk.Usign (h : Disk q) : U q*U (-q)=U (q^2) := by
  unfold U
  rw [show (-q)^10=q^10 by ring,show (-q)^9= -(q^9) by ring,mul_mul_mul_comm,
    qp_sign _ (h.pow (by decide : 0<10)).lt,qp_sign _ (h.pow (by decide : 0<10)).lt]
  ring

private lemma Disk.Wsign (h : Disk q) : W q*W (-q)=W (q^2) := by
  unfold W
  rw [show (-q)^10=q^10 by ring,show (-q)^3= -(q^3) by ring,show (-q)^7= -(q^7) by ring,
    mul_mul_mul_comm,qp_sign _ (h.pow (by decide : 0<10)).lt,qp_sign _ (h.pow (by decide : 0<10)).lt]
  ring

private def ratioZ (q : ℂ) := Z (q^2) / Z q

private lemma Disk.Yratio (h : Disk q) : Y (q^2)*ratioZ q=1 := by
  unfold ratioZ
  rw [← mul_div_assoc,← (h.pow (by decide : 0<2)).Ysplit,show (q^2)^5=q^10 by ring]
  exact div_self h.znz

private lemma prodS (h : Disk r) (a b c : ℕ) (d : ℤ)
    (ha : 0 < a) (hc : b+c=2*a) (hd : (b:ℤ)-a=d) :
    ts r a d = J (r^(2*a))*P (r^b) (r^(2*a))*P (r^c) (r^(2*a)) := hd ▸ h.ts a b c ha hc

private lemma prodU (h : Disk r) (a b c : ℕ) (d : ℤ)
    (ha : 0 < a) (hc : b+c=2*a) (hd : (b:ℤ)-a=d) :
    tu r a d = J (r^(2*a))*P (-(r^b)) (r^(2*a))*P (-(r^c)) (r^(2*a)) := hd ▸ h.tu a b c ha hc

private lemma addFive (h : Disk q) :
    Y q^2 * R (q^2)*S q = R q*(W q*S (q^2)+q*U q*R (q^2)) ∧
    Y q^2 * S (q^2)*R q = S q*(W q*S (q^2)-q*U q*R (q^2)) := by
  obtain ⟨r,hr,eq⟩ := h.root
  have p : tu r 5 (-3)*ts r 5 (-1) = ts r 10 (-4)*ts r 10 (-2) +
      q*(ts r 10 6*ts r 10 8) ∧
      ts r 5 (-3)*tu r 5 (-1) = ts r 10 (-4)*ts r 10 (-2) -
      q*(ts r 10 6*ts r 10 8) := by
    have hh := mixed hr 5 (-3) (-1) (by decide)
    norm_num [eq] at hh
    exact hh
  have e1 : ts r 5 (-3) = J (q^5)*R q := by
    erw [prodS hr 5 2 8 (-3) (by decide) (by decide) (by decide),R,← eq]; ring
  have e2 : ts r 5 (-1) = J (q^5)*S q := by
    erw [prodS hr 5 4 6 (-1) (by decide) (by decide) (by decide),S,← eq]; ring
  have e3 : tu r 5 (-3)*R q = J (q^5)*R (q^2) := by
    erw [prodU hr 5 2 8 (-3) (by decide) (by decide) (by decide),R,R,← eq]
    have a := qp_sign (r^2) (hr.pow (by decide : 0<10)).lt
    have b := qp_sign (r^8) (hr.pow (by decide : 0<10)).lt
    ring_nf at a b ⊢
    rw [← a,← b]; ring
  have e4 : tu r 5 (-1)*S q = J (q^5)*S (q^2) := by
    erw [prodU hr 5 4 6 (-1) (by decide) (by decide) (by decide),S,S,← eq]
    have a := qp_sign (r^4) (hr.pow (by decide : 0<10)).lt
    have b := qp_sign (r^6) (hr.pow (by decide : 0<10)).lt
    ring_nf at a b ⊢
    rw [← a,← b]; ring
  have e5 : ts r 10 (-4)=Z q*W q := by
    erw [prodS hr 10 6 14 (-4) (by decide) (by decide) (by decide),Z,W,← eq]; ring
  have e6 : ts r 10 (-2)=Z q*S (q^2) := by
    erw [prodS hr 10 8 12 (-2) (by decide) (by decide) (by decide),Z,S,← eq]; ring
  have e7 : ts r 10 6=Z q*R (q^2) := by
    erw [prodS hr 10 16 4 6 (by decide) (by decide) (by decide),Z,R,← eq]; ring
  have e8 : ts r 10 8=Z q*U q := by
    erw [prodS hr 10 18 2 8 (by decide) (by decide) (by decide),Z,U,← eq]; ring
  rw [e1,e2,e5,e6,e7,e8] at p
  rw [h.Ysplit] at p e3 e4
  constructor <;> apply mul_left_cancel₀ (pow_ne_zero 2 h.znz)
  · linear_combination R q*p.1 - Y q*Z q*S q*e3
  linear_combination S q*p.2 - Y q*Z q*R q*e4

private lemma addTen (h : Disk q) :
    U (-q)*W q - U q*W (-q) = 2*q*ratioZ q^2*U (q^2)*W (q^2) := by
  have a : tu q 5 (-4)*ts q 5 (-2) = ts q 10 (-6)*ts q 10 (-2) +
      q*(ts q 10 4*ts q 10 8) ∧
      ts q 5 (-4)*tu q 5 (-2) = ts q 10 (-6)*ts q 10 (-2) -
      q*(ts q 10 4*ts q 10 8) := by
    have hh := mixed h 5 (-4) (-2) (by decide)
    norm_num at hh
    exact hh
  have e1 : tu q 5 (-4)=Z q*U (-q) := by
    erw [prodU h 5 1 9 (-4) (by decide) (by decide) (by decide),Z,U]; ring
  have e2 : ts q 5 (-4)=Z q*U q := by
    erw [prodS h 5 1 9 (-4) (by decide) (by decide) (by decide),Z,U]; ring
  have e3 : tu q 5 (-2)=Z q*W (-q) := by
    erw [prodU h 5 3 7 (-2) (by decide) (by decide) (by decide),Z,W]; ring
  have e4 : ts q 5 (-2)=Z q*W q := by
    erw [prodS h 5 3 7 (-2) (by decide) (by decide) (by decide),Z,W]; ring
  have e5 : ts q 10 4=Z (q^2)*W (q^2) := by
    erw [prodS h 10 14 6 4 (by decide) (by decide) (by decide),Z,W]; ring
  have e6 : ts q 10 8=Z (q^2)*U (q^2) := by
    erw [prodS h 10 18 2 8 (by decide) (by decide) (by decide),Z,U]; ring
  rw [e1,e2,e3,e4,e5,e6] at a
  unfold ratioZ
  have := h.znz
  field_simp
  linear_combination a.1-a.2

private lemma squareFive (h : Disk q) :
    Y q^2*S q^2*S (q^2) = S ((q^2)^2)*Y (-q)^2 -
      2*q^2*ratioZ q^2*U (-q)*S (q^2) := by
  obtain ⟨r,hr,eq⟩ := h.root
  have e1 : ts r 5 (-1) = J (q^5)*S q := by
    erw [prodS hr 5 4 6 (-1) (by decide) (by decide) (by decide),S,← eq]; ring
  have e2 : tu r 10 (-2)*S (q^2) = Z q*S ((q^2)^2) := by
    erw [prodU hr 10 8 12 (-2) (by decide) (by decide) (by decide),Z,S,S,← eq]
    have a := qp_sign (r^8) (hr.pow (by decide : 0<20)).lt
    have b := qp_sign (r^12) (hr.pow (by decide : 0<20)).lt
    ring_nf at a b ⊢
    rw [← a,← b]; ring
  have e3 : tu r 10 0 = Z q*Y (-q)^2 := by
    erw [prodU hr 10 10 10 0 (by decide) (by decide) (by decide),Z,Y,← eq]; ring
  have e4 : tu r 10 8 = Z q*U (-q) := by
    erw [prodU hr 10 18 2 8 (by decide) (by decide) (by decide),Z,U,← eq]; ring
  have g := h.pow (by decide : 0<10)
  have e5 : tu r 10 10 = 2*Z q*ratioZ q^2 := by
    have a : P (-1) (q^10) = 2*P (-(q^10)) (q^10) := by
      simpa [qPoch,show (1:ℂ)+1=2 by norm_num] using (qp_tail (-1) g.lt 1).symm
    have b : Z q*P (-(q^10)) (q^10) = Z (q^2) := by
      unfold Z J
      rw [qp_sign _ g.lt]; ring
    have c : ratioZ q = P (-(q^10)) (q^10) :=
      (div_eq_iff h.znz).mpr (by rw [mul_comm,b])
    erw [c,prodU hr 10 20 0 10 (by decide) (by decide) (by decide),pow_zero]
    rw [show r^(2*10)=q^10 by rw [← eq]; ring,a,Z,← eq]
    ring
  have a := squareTheta hr
  rw [e1,e3,e4,e5,h.Ysplit,show r^4=q^2 by rw [← eq];ring] at a
  apply mul_left_cancel₀ (pow_ne_zero 2 h.znz)
  linear_combination S (q^2)*a + Z q*Y (-q)^2*e2

private lemma Disk.sqD (h : Disk q) : Disk (q^2) := h.pow (by decide)

private lemma Disk.r2 (h : Disk q) : R (q^2) = U q*U (-q)*S ((q^2)^2) := by
  rw [h.Usign,h.sqD.Rsplit]

private lemma Disk.s2 (h : Disk q) : S (q^2) = R ((q^2)^2)*(W q*W (-q)) := by
  rw [h.Wsign,h.sqD.Ssplit]

private lemma Disk.twice (h : Disk q) :
    R ((q^2)^2)*S (q^2)^2 + S ((q^2)^2)*R (q^2)^2 =
      2*ratioZ q^2*W (q^2)*S ((q^2)^2)*R (q^2)*S (q^2) := by
  obtain ⟨a,b⟩ := addFive h.sqD
  calc
    _ = (Y (q^2)*ratioZ q)^2 *
        (R ((q^2)^2)*S (q^2)^2 + S ((q^2)^2)*R (q^2)^2) := by rw [h.Yratio]; ring
    _ = _ := by
      linear_combination ratioZ q^2*S (q^2)*a + ratioZ q^2*R (q^2)*b

private lemma Disk.dissect (h : Disk q) :
    Y q^2*R ((q^2)^2)*S ((q^2)^2) =
      U q*S ((q^2)^2)^2 + q*W q*R ((q^2)^2)^2 := by
  have a := (addFive h).2
  rw [h.Rsplit,h.Ssplit] at a
  have b := addTen h
  have c := h.twice
  rw [← h.Usign,← h.Wsign] at b
  rw [← h.Wsign] at c
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 h.sqD.snz) h.unz)
  rw [h.r2] at a c
  rw [h.s2] at a c ⊢
  linear_combination
    R ((q^2)^2)*S ((q^2)^2)*a +
    U q*W q*(R ((q^2)^2)*(W q*W (-q)))*R ((q^2)^2)*S ((q^2)^2)^2*b -
    q*U q*W q*R ((q^2)^2)*c

-- The modular terms in the five residuals.
private def B (q : ℂ) := q * thetaPsi (q^5) * rrH (q^2)
private def D (q : ℂ) := qPochInf (q^5) (q^5) * rrG (q^2) * rrH q / rrH (q^2)
private def C (q : ℂ) := q * rrH q * ramanujanTheta (-(q^9)) (-q)
private def E (q : ℂ) := thetaPhi (-(q^5)) * rrG q
private def T (q : ℂ) := thetaPhi (-q) * rrG q

private lemma Disk.bval (h : Disk q) :
    B q = q * Z q^2 / (J (q^5)*S (q^2)) := by
  rw [B,(h.pow (by decide : 0<5)).psiProd,h.sqD.rr.2,Z,show (q^5)^2=q^10 by ring]
  ring

private lemma Disk.dval (h : Disk q) :
    D q = J (q^5)*S (q^2)/(R (q^2)*S q) := by
  change J (q^5)*rrG (q^2)*rrH q/rrH (q^2) = _
  rw [h.rr.2,h.sqD.rr.1,h.sqD.rr.2,div_div_eq_mul_div]
  ring

private lemma Disk.d2val (h : Disk q) :
    D (q^2) = Z q*S ((q^2)^2)/(R ((q^2)^2)*S (q^2)) := by
  rw [h.sqD.dval,Z,show (q^2)^5=q^10 by ring]

private lemma Disk.cval (h : Disk q) :
    C q = q * Z q * U q / (R (q^2)*W q) := by
  rw [C,h.rr.2,h.ramProd,h.Ssplit]
  ring

private lemma Disk.cneg (h : Disk q) :
    C (-q) = -(q * Z q * U (-q) / (R (q^2)*W (-q))) := by
  rw [h.neg.cval,neg_sq,show Z (-q)=Z q by unfold Z;ring]
  ring

private lemma Disk.eval (h : Disk q) :
    E q = Z q*Y q^2/(U q*S (q^2)) := by
  rw [E,(h.pow (by decide : 0<5)).phiProd,h.rr.1,h.Rsplit,Z,Y,show (q^5)^2=q^10 by ring]
  ring

private lemma Disk.tval (h : Disk q) :
    T q = Z q*Y q^2*U q*R (q^2)*W q^2 := by
  have hp : thetaPhi (-q)=J q^2/J (q^2) := by
    rw [h.phiProd,h.two,eq_div_iff h.sqD.jnz]; ring
  rw [T,hp,h.rr.1,h.five,h.sqD.five,show (q^2)^5=q^10 by ring,h.Ysplit,h.Rsplit,h.Ssplit]
  change (Y q*Z q*(U q*S (q^2))*(R (q^2)*W q))^2 /
    (Z q*R (q^2)*S (q^2))*(1/(U q*S (q^2))) = _
  have := h.unz
  have := h.sqD.snz
  have := h.sqD.rnz
  have := h.znz
  field_simp

private lemma Disk.Aeq (h : Disk q) : mtcA q = D q + 2*B q := by
  change rrG q^2 * J (q^5) / rrH q = _
  rw [h.rr.1,h.rr.2,h.dval,h.bval]
  have hy := (h.pow (by decide : 0<5)).jnz
  have := h.rnz
  have := h.snz
  have := h.sqD.rnz
  have := h.sqD.snz
  field_simp
  obtain ⟨a,b⟩ := addFive h
  rw [h.Ysplit,h.Rsplit]
  rw [h.Rsplit] at a b
  linear_combination Z q^2*S q*S (q^2)*a - Z q^2*(U q*S (q^2))*S (q^2)*b

private lemma Disk.Ceq (h : Disk q) : C q + C (-q) = -(2*B (q^2)) := by
  have a := addTen h
  rw [← h.Usign,← h.Wsign] at a
  have b : B (q^2) = q^2*Z q*ratioZ q^2 / S ((q^2)^2) := by
    rw [h.sqD.bval,show (q^2)^5=q^10 by ring,ratioZ]
    change q^2*Z (q^2)^2 / (Z q*S ((q^2)^2)) = _
    have := h.znz
    field_simp
  rw [h.cval,h.cneg,b,h.r2]
  have := h.unz
  have := h.neg.unz
  have := h.wnz
  have := h.neg.wnz
  have := (h.pow (by decide : 0<4)).snz
  rw [show (q^2)^2=q^4 by ring]
  field_simp
  linear_combination -q*Z q*a

private lemma Disk.Eeq (h : Disk q) : E q = D (q^2) - C (-q) := by
  rw [h.eval,h.d2val,h.cneg,h.r2,h.s2]
  have := h.unz
  have := h.neg.unz
  have := h.wnz
  have := h.neg.wnz
  have := (h.pow (by decide : 0<4)).rnz
  have := (h.pow (by decide : 0<4)).snz
  rw [show (q^2)^2=q^4 by ring]
  field_simp
  rw [show q^4=(q^2)^2 by ring]
  linear_combination Z q*h.dissect

private lemma Disk.Teq (h : Disk q) : T q = D (q^2) + C (-q) := by
  have a := squareFive h
  rw [h.Ssplit] at a
  have b := h.neg.dissect
  rw [neg_sq] at b
  have c := addTen h
  rw [← h.Usign,← h.Wsign] at c
  have e : Y q^2*U q*R (q^2)^2*W q^2*S (q^2)*R ((q^2)^2) =
      S ((q^2)^2)*R (q^2) - q*U (-q)*R ((q^2)^2)^2*W q := by
    rw [h.r2,h.s2] at a ⊢
    linear_combination U q*R ((q^2)^2)*a + U q*b + q*R ((q^2)^2)^2*c
  rw [h.tval,h.d2val,h.cneg]
  have := h.sqD.rnz
  have := h.sqD.snz
  have := h.neg.wnz
  have := (h.pow (by decide : 0<4)).rnz
  rw [show (q^2)^2=q^4 by ring]
  field_simp
  rw [show q^4=(q^2)^2 by ring]
  rw [h.s2] at e ⊢
  linear_combination Z q * W (-q)*e

private lemma Disk.M4 (h : Disk q) : mtcM4 q = -mtcM3 (q^2) := by
  have a := h.neg.Teq
  rw [T,neg_neg,neg_sq] at a
  change mockPsi0 q - mtcPhi (q^2) - C q =
    -(mockPhi0 (-(q^2)) + mtcPhi (q^2) - D (q^2))
  linear_combination h.secondParity + a

private lemma Disk.M5 (h : Disk q) : mtcM5 q = 2*mtcM3 (q^2) := by
  change mockF0 q + 2*mtcPhi (q^2) - E q =
    2*(mockPhi0 (-(q^2)) + mtcPhi (q^2) - D (q^2))
  rw [h.Eeq]
  have a := h.Teq
  rw [T] at a
  linear_combination firstParity q h.lt - a

private lemma Disk.M2 (h : Disk q) : mtcM2 q = -mtcM3 q := by
  obtain ⟨r,hr,rfl⟩ := h.root
  have a := hr.M4
  have b := hr.neg.M4
  rw [neg_sq] at b
  change mockPsi0 r - mtcPhi (r^2) - C r = _ at a
  change mockPsi0 (-r) - mtcPhi ((-r)^2) - C (-r) = _ at b
  rw [neg_sq] at b
  change mockBigF0 (r^2) - 1 - mtcPhi (r^2) + B (r^2) = _
  linear_combination (a+b + hr.Ceq - hr.bigParity)/2

private lemma Disk.M1 (h : Disk q) : mtcM1 q = -3*mtcM3 q := by
  have a : mockBigF0 q - 1 - mtcPhi q + B q =
      -(mockPhi0 (-q) + mtcPhi q - D q) := h.M2
  change mockChi0 q - 2 - 3*mtcPhi q + mtcA q =
    -3*(mockPhi0 (-q) + mtcPhi q - D q)
  linear_combination chiRelation h.lt + h.Aeq + 2*a

private lemma origin :
    mtcM1 0 = 0 ∧ mtcM2 0 = 0 ∧ mtcM3 0 = 0 ∧ mtcM4 0 = 0 ∧ mtcM5 0 = 0 := by
  have t : thetaPhi 0 = 1 := by
    unfold thetaPhi
    rw [tsum_eq_single 0]
    · simp
    exact fun n hn => zero_pow (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn))
  have g : rrG 0 = 1 := by
    unfold rrG
    rw [tsum_eq_single 0]
    · simp [qPoch]
    intro n hn; simp [zero_pow,hn]
  have h : rrH 0 = 1 := by
    unfold rrH
    rw [tsum_eq_single 0]
    · simp [qPoch]
    intro n hn; rw [zero_pow (by omega : n^2+n ≠ 0),zero_div]
  have p : mockPhi0 0 = 1 := by
    unfold mockPhi0
    rw [tsum_eq_single 0]
    · simp [qPoch]
    intro n hn; rw [zero_pow (pow_ne_zero 2 hn),mul_zero]
  have f : mockF0 0 = 1 := by
    unfold mockF0
    rw [tsum_eq_single 0]
    · simp [qPoch]
    intro n hn; rw [zero_pow (pow_ne_zero 2 hn),zero_div]
  have b : mockBigF0 0 = 1 := by
    unfold mockBigF0
    rw [tsum_eq_single 0]
    · simp [qPoch]
    intro n hn; rw [zero_pow (mul_ne_zero (by decide) (pow_ne_zero 2 hn)),zero_div]
  have c : mockChi0 0 = 1 := by
    unfold mockChi0
    rw [tsum_eq_single 0]
    · simp [qPoch]
    intro n hn; rw [zero_pow hn,zero_div]
  have m : mtcPhi 0 = 0 := by
    unfold mtcPhi
    rw [tsum_eq_single 0]
    · simp [qPoch]
    intro n hn; rw [zero_pow (mul_ne_zero (by decide) (pow_ne_zero 2 hn)),zero_div]
  have s : mockPsi0 0 = 0 := by
    unfold mockPsi0
    have he (n : ℕ) : (0:ℂ)^((n+1)*(n+2)/2) = 0 := by
      have : 2 ≤ (n+1)*(n+2) := by nlinarith
      exact zero_pow (by omega)
    simp only [he,mul_zero,tsum_zero]
  norm_num [mtcM1,mtcM2,mtcM3,mtcM4,mtcM5,mtcA,qPochInf,t,g,h,p,f,b,c,m,s]

private lemma transfer (f : ℂ → ℂ) (hf : f 0=0) (n : ℕ) (hn : 0 < n)
    (rel : ∀ q, Disk q → (f q = 0 ↔ mtcM3 (q^n) = 0)) :
    (∀ q : ℂ, ‖q‖ < 1 → f q=0) ↔ (∀ q : ℂ, ‖q‖ < 1 → mtcM3 q=0) := by
  constructor
  · intro h q hq
    by_cases e : q=0
    · rw [e,origin.2.2.1]
    obtain ⟨r,hr,rfl⟩ : ∃ r : ℂ, Disk r ∧ r^n=q := by
      obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq q hn
      rw [← hr,norm_pow] at hq
      exact ⟨r,⟨fun a => e (by rw [← hr,a,zero_pow hn.ne']),lt_of_not_ge fun a =>
        hq.not_ge (one_le_pow₀ a)⟩,hr⟩
    exact (rel r hr).mp (h r hr.lt)
  intro h q hq
  by_cases e : q=0
  · rw [e,hf]
  have hd : Disk q := ⟨e,hq⟩
  exact (rel q hd).mpr (h _ (hd.pow hn).lt)

end

theorem solution:
    List.TFAE [(∀ q : ℂ, ‖q‖ < 1 → mtcM1 q = 0),
      (∀ q : ℂ, ‖q‖ < 1 → mtcM2 q = 0),
      (∀ q : ℂ, ‖q‖ < 1 → mtcM3 q = 0),
      (∀ q : ℂ, ‖q‖ < 1 → mtcM4 q = 0),
      (∀ q : ℂ, ‖q‖ < 1 → mtcM5 q = 0)] := by
  obtain ⟨a,b,_,c,d⟩ := origin
  tfae_have 1 ↔ 3 := transfer mtcM1 a 1 (by decide) fun q h => by simp [h.M1]
  tfae_have 2 ↔ 3 := transfer mtcM2 b 1 (by decide) fun q h => by simp [h.M2]
  tfae_have 4 ↔ 3 := transfer mtcM4 c 2 (by decide) fun q h => by simp [h.M4]
  tfae_have 5 ↔ 3 := transfer mtcM5 d 2 (by decide) fun q h => by simp [h.M5]
  tfae_finish
