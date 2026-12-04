-- Prove2me | solution 1 for BeatingGV42.corollary_4_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:15:19.126445+00:00
-- url     : https://prove2.me/submissions/9897344b-84d8-45cb-a590-39b2880fed05

import Mathlib
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_f1.hex_64.Def_BeatingGV42_zeta
import Theorems.hex_2d.hex_b5.Thm_AlgebraicCurve_Place_finite_setOf_deg_eq
import Definitions.hex_42.hex_99.Def_BeatingGV42_degClasses
import Definitions.hex_aa.hex_87.Def_BeatingGV42_classNumber
import Definitions.hex_92.hex_cf.Def_BeatingGV42_goppaCode
import Definitions.hex_f9.hex_a4.Def_BeatingGV42_truncWE
import Theorems.hex_4a.hex_34.Thm_BeatingGV42_lemma_4_3
import Theorems.hex_bf.hex_29.Thm_AlgebraicCurve_card_sub_one_mul_card_effectiveDivisors_eq

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve

namespace BeatingGV42.Dev.A

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

lemma degree_nonneg' {E : Divisor k F} (hE : 0 ≤ E) : 0 ≤ Divisor.degree E := by
  have : Divisor.degree E = ∑ v ∈ E.support, E v * (v.deg : ℤ) := by
    conv_lhs => rw [← Finsupp.sum_single E]
    rw [Finsupp.sum, map_sum]
    simp
  rw [this]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (hE v) (by positivity)

lemma le_degree {E : Divisor k F} (hE : 0 ≤ E) (v : Place k F) :
    E v * (v.deg : ℤ) ≤ Divisor.degree E := by
  classical
  have h : (0 : Divisor k F) ≤ E - Finsupp.single v (E v) := by
    intro w
    by_cases hw : w = v
    · subst hw; simp
    · simp [Finsupp.single_eq_of_ne hw]
      exact hE w
  have := degree_nonneg' h
  rw [map_sub, Divisor.degree_single] at this
  omega

lemma one_le_deg [IsCurveOver k F] (v : Place k F) : 1 ≤ v.deg := by
  have := IsCurveOver.finite_residueField (K := k) v
  exact Module.finrank_pos

lemma finite_eff [Finite k] [IsCurveOver k F] [Algebra.EssFiniteType k F] (r : ℤ) :
    {E : Divisor k F | 0 ≤ E ∧ Divisor.degree E = r}.Finite := by
  classical
  have hT : {v : Place k F | v.deg ≤ r.toNat}.Finite := by
    have : {v : Place k F | v.deg ≤ r.toNat} =
        ⋃ d ∈ Set.Iic r.toNat, {v : Place k F | v.deg = d} := by
      ext v; simp
    rw [this]
    exact (Set.finite_Iic _).biUnion fun d _ => Place.finite_setOf_deg_eq k F d
  set T := hT.toFinset with hTdef
  have key : {E : Divisor k F | 0 ≤ E ∧ Divisor.degree E = r} ⊆
      (T.finsupp fun _ => Finset.Icc (0:ℤ) r : Finset (Divisor k F)) := by
    rintro E ⟨hE, hd⟩
    have hv : ∀ v, E v ≠ 0 → (v.deg : ℤ) ≤ r ∧ E v ≤ r := by
      intro v hv
      have h1 : 1 ≤ E v := by
        have : (0:ℤ) ≤ E v := hE v
        omega
      have h2 : (1:ℤ) ≤ v.deg := by exact_mod_cast one_le_deg v
      have h3 := le_degree hE v
      rw [hd] at h3
      constructor
      · nlinarith
      · nlinarith
    rw [Finset.mem_coe, Finset.mem_finsupp_iff]
    constructor
    · intro v hvs
      rw [Finsupp.mem_support_iff] at hvs
      rw [hTdef, Set.Finite.mem_toFinset]
      have := (hv v hvs).1
      simp only [Set.mem_setOf_eq]
      omega
    · intro v _
      rw [Finset.mem_Icc]
      refine ⟨hE v, ?_⟩
      by_cases h : E v = 0
      · rw [h, ← hd]; exact degree_nonneg' hE
      · exact (hv v h).2
  exact (Finset.finite_toSet _).subset key

/-- Effective divisors of degree `r` avoiding the places in `S`. -/
def Av (S : Finset (Place k F)) (r : ℤ) : Set (Divisor k F) :=
  {E | 0 ≤ E ∧ Divisor.degree E = r ∧ ∀ p ∈ S, E p = 0}

lemma finite_Av [Finite k] [IsCurveOver k F] [Algebra.EssFiniteType k F]
    (S : Finset (Place k F)) (r : ℤ) : (Av S r).Finite :=
  (finite_eff r).subset fun _ h => ⟨h.1, h.2.1⟩

lemma Av_neg (S : Finset (Place k F)) {r : ℤ} (hr : r < 0) : Av S r = ∅ := by
  ext E
  simp only [Av, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2, _⟩
  have := degree_nonneg' h1
  omega

lemma ncard_Av_insert [Finite k] [IsCurveOver k F] [Algebra.EssFiniteType k F]
    [DecidableEq (Place k F)]
    (S : Finset (Place k F)) (p : Place k F) (hp : p ∉ S) (hdeg : p.deg = 1) (r : ℤ) :
    (Av S r).ncard = (Av (insert p S) r).ncard + (Av S (r - 1)).ncard := by
  classical
  have hdisj : Disjoint (Av (insert p S) r)
      ((fun E => E + Finsupp.single p 1) '' Av S (r - 1)) := by
    rw [Set.disjoint_left]
    rintro E hE ⟨E', hE', rfl⟩
    have h0 := hE.2.2 p (Finset.mem_insert_self _ _)
    have h1 : (0:ℤ) ≤ E' p := hE'.1 p
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h0
    omega
  have hun : Av S r = Av (insert p S) r ∪ (fun E => E + Finsupp.single p 1) '' Av S (r - 1) := by
    ext E
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h : E p = 0
      · left
        refine ⟨h1, h2, fun q hq => ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact h
        · exact h3 q hq
      · right
        refine ⟨E - Finsupp.single p 1, ⟨?_, ?_, ?_⟩, by simp⟩
        · intro w
          by_cases hw : w = p
          · subst hw
            have : (0:ℤ) ≤ E w := h1 w
            simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply, Finsupp.single_eq_same]
            omega
          · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply,
              Finsupp.single_eq_of_ne hw, sub_zero]
            exact h1 w
        · rw [map_sub, Divisor.degree_single, hdeg, h2]; simp
        · intro q hq
          have : q ≠ p := fun e => hp (e ▸ hq)
          rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne this, h3 q hq, sub_zero]
    · rintro (⟨h1, h2, h3⟩ | ⟨E', ⟨h1, h2, h3⟩, rfl⟩)
      · exact ⟨h1, h2, fun q hq => h3 q (Finset.mem_insert_of_mem hq)⟩
      · refine ⟨add_nonneg h1 (Finsupp.single_nonneg.mpr zero_le_one), ?_, ?_⟩
        · rw [map_add, Divisor.degree_single, hdeg, h2]; simp
        · intro q hq
          have : q ≠ p := fun e => hp (e ▸ hq)
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne this, h3 q hq, add_zero]
  conv_lhs => rw [hun]
  rw [Set.ncard_union_eq hdisj (finite_Av _ _) ((finite_Av _ _).image _),
    Set.ncard_image_of_injective _ (add_left_injective _)]

noncomputable def Bs (S : Finset (Place k F)) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((Av S (n : ℤ)).ncard : ℤ)

lemma coeff_one_sub_X_mul (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X) * f) =
      PowerSeries.coeff n f - if n = 0 then 0 else PowerSeries.coeff (n - 1) f := by
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp
  | succ n => rw [PowerSeries.coeff_succ_X_mul]; simp

lemma Bs_empty : Bs (∅ : Finset (Place k F)) = zeta k F := by
  ext n
  have : Av (∅ : Finset (Place k F)) (n : ℤ) =
      {E : Divisor k F | 0 ≤ E ∧ Divisor.degree E = (n : ℤ)} := by
    ext E; simp [Av]
  simp only [Bs, zeta, PowerSeries.coeff_mk]
  unfold effCount
  rw [this]
  rfl

lemma Bs_eq [Finite k] [IsCurveOver k F] [Algebra.EssFiniteType k F]
    (S : Finset (Place k F)) (hS : ∀ p ∈ S, p.deg = 1) :
    Bs S = zeta k F * (1 - PowerSeries.X) ^ S.card := by
  classical
  induction S using Finset.induction with
  | empty => rw [Bs_empty]; simp
  | insert p S hp ih =>
    have ih' := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hd := hS p (Finset.mem_insert_self _ _)
    have : Bs (insert p S) = (1 - PowerSeries.X) * Bs S := by
      ext n
      rw [coeff_one_sub_X_mul]
      simp only [Bs, PowerSeries.coeff_mk]
      have h := ncard_Av_insert S p hp hd (n : ℤ)
      split_ifs with hn
      · subst hn
        rw [Av_neg S (r := ((0:ℕ):ℤ) - 1) (by simp), Set.ncard_empty] at h
        omega
      · have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        rw [this]
        omega
    rw [this, ih', Finset.card_insert_of_notMem hp, pow_succ]
    ring

end BeatingGV42.Dev.A
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve

namespace BeatingGV42.Dev.A

lemma hasSum_one_sub_X (f : PowerSeries ℤ) (t s : ℝ)
    (h : HasSum (fun n => ((PowerSeries.coeff n f : ℤ) : ℝ) * t ^ n) s) :
    HasSum (fun n => ((PowerSeries.coeff n ((1 - PowerSeries.X) * f) : ℤ) : ℝ) * t ^ n) ((1 - t) * s) := by
  have hshift : HasSum (fun n => (if n = 0 then 0 else ((PowerSeries.coeff (n - 1) f : ℤ) : ℝ)) * t ^ n)
      (t * s) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, if_true, zero_mul, sub_zero, Nat.add_one_ne_zero, if_false,
      Nat.add_sub_cancel]
    refine (h.mul_left t).congr_fun fun n => ?_
    rw [pow_succ]; ring
  have := h.sub hshift
  rw [show (1 - t) * s = s - t * s by ring]
  refine this.congr_fun fun n => ?_
  rw [coeff_one_sub_X_mul]
  push_cast
  split_ifs <;> ring

lemma hasSum_one_sub_X_pow (f : PowerSeries ℤ) (t s : ℝ)
    (h : HasSum (fun n => ((PowerSeries.coeff n f : ℤ) : ℝ) * t ^ n) s) (w : ℕ) :
    HasSum (fun n => ((PowerSeries.coeff n (f * (1 - PowerSeries.X) ^ w) : ℤ) : ℝ) * t ^ n)
      (s * (1 - t) ^ w) := by
  induction w with
  | zero => simpa using h
  | succ w ih =>
    have := hasSum_one_sub_X _ t _ ih
    rw [show f * (1 - PowerSeries.X) ^ (w + 1) =
        (1 - PowerSeries.X) * (f * (1 - PowerSeries.X) ^ w) by rw [pow_succ]; ring,
      show s * (1 - t) ^ (w + 1) = (1 - t) * (s * (1 - t) ^ w) by rw [pow_succ]; ring]
    exact this

end BeatingGV42.Dev.A

namespace BeatingGV42

theorem chk_corollary_4_5 (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [IsCurveOver k F] [Algebra.EssFiniteType k F] (hC : ConstantsAreBase k F)
    {N : ℕ} (P : Fin N → Place k F) (hP : Function.Injective P) (hdeg : ∀ i, (P i).deg = 1)
    (m : ℕ) (hm : 2 * (genusFF k F : ℤ) - 2 < m) (hmN : m < N)
    (G : Pic k F → Divisor k F)
    (hG : ∀ γ ∈ degClasses k F m, (QuotientAddGroup.mk (G γ) : Pic k F) = γ ∧ ∀ i, G γ (P i) = 0)
    (w : ℕ) (hw : 1 ≤ w) (hwN : w ≤ N) (t : ℝ) (ht : 0 < t) (ht' : t < 1 / (Nat.card k : ℝ)) :
    (∑ᶠ γ ∈ degClasses k F m, (weightDist (goppaCode P (G γ)) w : ℝ)) / (classNumber k F : ℝ) ≤
      ((Nat.card k : ℝ) - 1) / (classNumber k F : ℝ) * (N.choose w : ℝ) * zetaAt k F t *
        t ^ (-((m : ℤ) - N + w)) * (1 - t) ^ w := by
  classical
  have : Fintype k := Fintype.ofFinite k
  have hN : 0 < N := by omega
  rw [BeatingGV42.lemma_4_3 k F hC P hP hdeg m hm hmN G hG w hw hwN]
  set q := Nat.card k with hq
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hsumm : Summable fun r : ℕ => (effCount k F r : ℝ) * t ^ r := by
    obtain ⟨N0, _, h0⟩ := card_sub_one_mul_card_effectiveDivisors_eq k F hC
    set h := Nat.card (Pic0 k F) with hh
    have hbound : ∀ n, N0 ≤ n → effCount k F n ≤ h * q ^ (n + 1) := by
      intro n hn
      have hD : ∃ D : Divisor k F, Divisor.degree D = (n : ℤ) :=
        ⟨Finsupp.single (P ⟨0, hN⟩) n, by rw [Divisor.degree_single, hdeg]; simp⟩
      have e := h0 n hn hD
      calc effCount k F n ≤ (q - 1) * effCount k F n :=
            Nat.le_mul_of_pos_left _ (by omega)
        _ = h * (q ^ (n + 1 - genusFF k F) - 1) := e
        _ ≤ h * q ^ (n + 1) := Nat.mul_le_mul_left _
            (le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)))
    have hqt : (q:ℝ) * t < 1 := by
      have := (lt_div_iff₀ (by linarith : (0:ℝ) < q)).mp ht'
      linarith
    rw [← summable_nat_add_iff N0]
    have hg : Summable fun n : ℕ => ((h:ℝ) * q ^ (N0 + 1) * t ^ N0) * ((q:ℝ) * t) ^ n :=
      (summable_geometric_of_lt_one (by positivity) hqt).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hg
    have hb : (effCount k F (n + N0) : ℝ) ≤ h * q ^ (n + N0 + 1) := by
      exact_mod_cast hbound (n + N0) (by omega)
    calc (effCount k F (n + N0) : ℝ) * t ^ (n + N0)
        ≤ (h * q ^ (n + N0 + 1)) * t ^ (n + N0) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = ((h:ℝ) * q ^ (N0 + 1) * t ^ N0) * ((q:ℝ) * t) ^ n := by
          rw [show n + N0 + 1 = (N0 + 1) + n by omega, pow_add (q:ℝ), pow_add t, mul_pow]
          ring
  have hZ : HasSum (fun n => ((PowerSeries.coeff n (zeta k F) : ℤ) : ℝ) * t ^ n) (zetaAt k F t) := by
    have : (fun n => ((PowerSeries.coeff n (zeta k F) : ℤ) : ℝ) * t ^ n) =
        fun r : ℕ => (effCount k F r : ℝ) * t ^ r := by
      funext n
      simp [zeta]
    rw [this]
    exact hsumm.hasSum
  have hprod := BeatingGV42.Dev.A.hasSum_one_sub_X_pow _ t _ hZ w
  obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
    (n := w) (by simpa using hwN)
  have hnn : ∀ n, 0 ≤ PowerSeries.coeff n (zeta k F * (1 - PowerSeries.X) ^ w) := by
    intro n
    have hB := BeatingGV42.Dev.A.Bs_eq (k := k) (S.image P) (fun p hp => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact hdeg i)
    rw [Finset.card_image_of_injective _ hP, hSc] at hB
    rw [← hB, BeatingGV42.Dev.A.Bs, PowerSeries.coeff_mk]
    exact Int.natCast_nonneg _
  have hZnn : 0 ≤ zetaAt k F t := tsum_nonneg fun r => by positivity
  have h1t : 0 ≤ 1 - t := by
    have : 1 / (q:ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  have hcoeff : (coeffZ ((m : ℤ) - N + w) (zeta k F * (1 - PowerSeries.X) ^ w) : ℝ) ≤
      zetaAt k F t * t ^ (-((m : ℤ) - N + w)) * (1 - t) ^ w := by
    set r : ℤ := (m : ℤ) - N + w with hr
    unfold coeffZ
    split_ifs with hneg
    · rw [Int.cast_zero]
      have := zpow_nonneg ht.le (-r)
      have := pow_nonneg h1t w
      positivity
    · have hle := le_hasSum hprod r.toNat (fun j _ => mul_nonneg
        (by exact_mod_cast hnn j) (pow_nonneg ht.le j))
      have htr : t ^ r.toNat = t ^ r := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (not_lt.mp hneg)]
      rw [htr] at hle
      have hpos : 0 < t ^ r := zpow_pos ht r
      rw [zpow_neg]
      rw [show zetaAt k F t * (t ^ r)⁻¹ * (1 - t) ^ w =
        (zetaAt k F t * (1 - t) ^ w) / t ^ r by rw [div_eq_mul_inv]; ring]
      rw [le_div_iff₀ hpos]
      exact hle
  have hpre : 0 ≤ ((q:ℝ) - 1) / (classNumber k F : ℝ) * (N.choose w : ℝ) := by
    have : (0:ℝ) ≤ (q:ℝ) - 1 := by linarith
    positivity
  have := mul_le_mul_of_nonneg_left hcoeff hpre
  refine this.trans (le_of_eq ?_)
  ring

end BeatingGV42
end

theorem solution : type_of% @BeatingGV42.chk_corollary_4_5 := @BeatingGV42.chk_corollary_4_5
