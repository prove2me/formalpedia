-- Prove2me | solution 1 for GL2QFT.Circuits.totalA_nonhard_stage_correct
-- status  : ACCEPTED   (disprove)
-- author  : @marozols
-- created : 2026-11-30T02:55:53.45366+00:00
-- url     : https://prove2.me/submissions/6b2e0928-64bc-4eb6-970d-f634a85ae9d0

import Definitions.hex_97.hex_09.Def_GL2QFT_Circuits_NonHardStages
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity Polynomial
open scoped ComplexConjugate Matrix
namespace MixedBlockCounterexample
-- Character parity calculation adapted from dmitry’s Apache-2.0 submission
-- 1852fef8-338a-4b92-bb2e-593d5e95b3e8 of the non-hard entry formula.
private theorem fieldData_three : ∃ D : FieldData, D.q = 3 ∧ D.p = 3 := by
  let f : (ZMod 3)[X] := X
  have hf : f.Monic := monic_X
  have hi : Irreducible f := irreducible_X
  have hdeg : f.natDegree = 1 := natDegree_X
  have : Fact (Irreducible f) := ⟨hi⟩
  let K := AdjoinRoot f
  have : Module.Finite (ZMod 3) K := (AdjoinRoot.powerBasis' hf).finite
  have : Finite K := Module.finite_of_finite (ZMod 3)
  let : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K = 3 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card,
      (AdjoinRoot.powerBasis' hf).finrank, AdjoinRoot.powerBasis'_dim, hdeg, pow_one]
  have : CharP K 3 := (Algebra.charP_iff (ZMod 3) K 3).mp inferInstance
  let E := FiniteField.Extension K 3 2
  let B := Field.powerBasisOfFiniteOfSeparable K E
  let F := minpoly K B.gen
  have hF : F.Monic := minpoly.monic B.isIntegral_gen
  have hI : Irreducible F := minpoly.irreducible B.isIntegral_gen
  have hN : F.natDegree = 2 := by
    rw [show F.natDegree = B.dim from B.natDegree_minpoly, ← B.finrank]
    exact FiniteField.finrank_extension K 3 2
  have : Fact (Irreducible F) := ⟨hI⟩
  let L := AdjoinRoot F
  have : Module.Finite K L := (AdjoinRoot.powerBasis' hF).finite
  have : Finite L := Module.finite_of_finite K
  let : Fintype L := Fintype.ofFinite _
  have hL : Fintype.card L = 3 ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := K), hc, (AdjoinRoot.powerBasis' hF).finrank,
      AdjoinRoot.powerBasis'_dim, hN]
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Lˣ)
  refine ⟨⟨3, Nat.prime_three, 1, by decide, f, hf, hi, hdeg, F, hF, hI, hN, (u : L), ?_⟩, rfl,rfl⟩
  rw [orderOf_units, hu, Nat.card_eq_fintype_card, Fintype.card_units, hL]
  norm_num

lemma card_Fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  have hdim : Module.finrank (ZMod D.p) D.Fq = D.r := by
    rw [(AdjoinRoot.powerBasis' D.f_monic).finrank, AdjoinRoot.powerBasis'_dim, D.f_deg]
  rw [Module.card_eq_pow_finrank (K := ZMod D.p) (V := D.Fq), ZMod.card, hdim, FieldData.q]

lemma card_Fq2 (D : FieldData) : Fintype.card D.Fq2 = D.q ^ 2 := by
  have hdim : Module.finrank D.Fq D.Fq2 = 2 := by
    rw [(AdjoinRoot.powerBasis' D.F_monic).finrank, AdjoinRoot.powerBasis'_dim, D.F_deg]
  rw [Module.card_eq_pow_finrank (K := D.Fq) (V := D.Fq2), card_Fq, hdim]

lemma h_ne_zero (D : FieldData) : D.h ≠ 0 := by
  intro h0
  have hord := D.h_order
  rw [h0, orderOf_zero] at hord
  have hq : 1 < D.q := D.one_lt_q
  change 0 = D.q ^ 2 - 1 at hord
  have hsq : 1 < D.q ^ 2 := by nlinarith
  omega

lemma gen_algebraMap (D : FieldData) : algebraMap D.Fq D.Fq2 D.gen = D.h ^ (D.q + 1) := by
  unfold FieldData.gen
  have hnorm := FiniteField.algebraMap_norm_eq_pow (K := D.Fq) (K' := D.Fq2) (x := D.h)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_Fq2, card_Fq] at hnorm
  have hq : 1 < D.q := D.one_lt_q
  have hsq : 1 ≤ D.q ^ 2 := by nlinarith
  have hdiv : (D.q ^ 2 - 1) / (D.q - 1) = D.q + 1 := by
    have hmul : D.q ^ 2 - 1 = (D.q + 1) * (D.q - 1) := by zify [hq.le, hsq]; ring
    rw [hmul, Nat.mul_div_cancel _ (by omega)]
  rwa [hdiv] at hnorm

lemma gen_order (D : FieldData) : orderOf D.gen = D.q - 1 := by
  have hinj := RingHom.injective (algebraMap D.Fq D.Fq2)
  have hord_map : orderOf ((algebraMap D.Fq D.Fq2).toMonoidHom D.gen) = orderOf D.gen :=
    orderOf_injective (algebraMap D.Fq D.Fq2).toMonoidHom hinj D.gen
  let hu : D.Fq2ˣ := Units.mk0 D.h (h_ne_zero D)
  have hu_pow : ((hu ^ (D.q + 1) : D.Fq2ˣ) : D.Fq2) = D.h ^ (D.q + 1) := by simp [hu]
  have hu_ord : orderOf hu = D.q ^ 2 - 1 := by
    rw [← orderOf_units, Units.val_mk0, D.h_order]; rfl
  change orderOf (algebraMap D.Fq D.Fq2 D.gen) = orderOf D.gen at hord_map
  rw [← hord_map, gen_algebraMap, ← hu_pow, orderOf_units, orderOf_pow, hu_ord]
  have hq : 1 < D.q := D.one_lt_q
  have hsq : 1 ≤ D.q ^ 2 := by nlinarith
  have hmul : D.q ^ 2 - 1 = (D.q - 1) * (D.q + 1) := by zify [hq.le, hsq]; ring
  rw [hmul, Nat.gcd_eq_right (dvd_mul_left (D.q + 1) (D.q - 1))]
  exact Nat.mul_div_cancel _ (by omega)

lemma exp_two_pi_I_mod {N : ℕ} (hN : 0 < N) {a b : ℕ} (hab : a ≡ b [MOD N]) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (N : ℂ)) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let k : ℤ := (a / N : ℤ) - (b / N : ℤ)
  have haN : (N : ℤ) * (a / N : ℤ) + (a % N : ℤ) = (a : ℤ) := by
    exact_mod_cast Nat.div_add_mod a N
  have hbN : (N : ℤ) * (b / N : ℤ) + (b % N : ℤ) = (b : ℤ) := by
    exact_mod_cast Nat.div_add_mod b N
  have hrZ : (a % N : ℤ) = (b % N : ℤ) := by exact_mod_cast (hab : a % N = b % N)
  have hZ : (a : ℤ) = (b : ℤ) + k * (N : ℤ) := by dsimp [k]; linarith
  have ha : (a : ℂ) = (b : ℂ) + (k : ℂ) * (N : ℂ) := by exact_mod_cast hZ
  have hexp : 2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ) =
      2 * Real.pi * Complex.I * (b : ℂ) / (N : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [ha]; field_simp [hN0]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma generator_surj (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : ∃ n : ℕ, D.gen ^ n = x := by
  have hq : 1 < D.q := D.one_lt_q
  have hg0 : D.gen ≠ 0 := by
    intro h0; have h1 := gen_order D; rw [h0, orderOf_zero] at h1; omega
  let u : D.Fqˣ := Units.mk0 D.gen hg0
  have hu_ord : orderOf u = D.q - 1 := by rw [← orderOf_units, Units.val_mk0, gen_order]
  have htop : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_le_card
    rw [Nat.card_zpowers, hu_ord, Nat.card_eq_fintype_card, Fintype.card_units, card_Fq]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top (Units.mk0 x hx))
  let N := D.q - 1
  have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (by omega)
  let r : ℕ := (k % (N : ℤ)).toNat
  have hr_cast : (r : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hNpos.ne')
  have huN : u ^ (N : ℤ) = 1 := by
    rw [zpow_natCast]; dsimp [N]; rw [← hu_ord, pow_orderOf_eq_one]
  have hk_eq : u ^ k = u ^ r := by
    have hdiv : (N : ℤ) * (k / (N : ℤ)) + k % (N : ℤ) = k := Int.mul_ediv_add_emod k N
    calc u ^ k = u ^ ((N : ℤ) * (k / (N : ℤ)) + k % (N : ℤ)) := by rw [hdiv]
      _ = (u ^ (N : ℤ)) ^ (k / (N : ℤ)) * u ^ (k % (N : ℤ)) := by rw [zpow_add, zpow_mul]
      _ = u ^ (r : ℤ) := by rw [huN, one_zpow, one_mul, hr_cast]
      _ = u ^ r := zpow_natCast u r
  exact ⟨r, by simpa [u] using congrArg (fun v : D.Fqˣ => (v : D.Fq)) (hk_eq.symm.trans hk)⟩

lemma dlog_spec (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.gen ^ D.dlog x = x := by
  have hex := generator_surj D hx
  unfold FieldData.dlog; rw [dif_pos hex]; exact Nat.find_spec hex

lemma chi_eq_of_pow (D : FieldData) (α : D.Lab) {x : D.Fq} (hx : x ≠ 0) {n : ℕ} (hn : D.gen ^ n = x) :
    D.chi α x = Complex.exp (2 * Real.pi * Complex.I * ((α.val * n : ℕ) : ℂ) / ((D.q - 1 : ℕ) : ℂ)) := by
  have hq : 1 < D.q := D.one_lt_q
  have hg0 : D.gen ≠ 0 := by
    intro h0; have h1 := gen_order D; rw [h0, orderOf_zero] at h1; omega
  let u := Units.mk0 D.gen hg0
  have hu : u ^ n = u ^ D.dlog x := by ext; simp [u, hn, dlog_spec D hx]
  have hmod_ord : n ≡ D.dlog x [MOD orderOf u] := pow_eq_pow_iff_modEq.mp hu
  rw [← orderOf_units, Units.val_mk0, gen_order D] at hmod_ord
  simp only [FieldData.chi, if_neg hx]
  exact exp_two_pi_I_mod (by omega) (hmod_ord.symm.mul_left α.val)

lemma chi_add (D : FieldData) (α β : D.Lab) (x : D.Fq) : D.chi (α + β) x = D.chi α x * D.chi β x := by
  have hq : 1 < D.q := D.one_lt_q
  have : NeZero (D.q - 1) := ⟨by omega⟩
  by_cases hx : x = 0
  · simp [FieldData.chi, hx]
  · obtain ⟨n, hn⟩ := generator_surj D hx
    rw [chi_eq_of_pow D (α + β) hx hn, chi_eq_of_pow D α hx hn, chi_eq_of_pow D β hx hn]
    have hm1 : (α + β).val * n ≡ (α.val + β.val) * n [MOD (D.q - 1)] := by
      rw [ZMod.val_add]; exact (Nat.mod_modEq (α.val + β.val) (D.q - 1)).mul_right n
    rw [exp_two_pi_I_mod (by omega) hm1, ← Complex.exp_add]; congr 1; push_cast; ring

lemma chi_mul (D : FieldData) (α : D.Lab) (x y : D.Fq) : D.chi α (x * y) = D.chi α x * D.chi α y := by
  by_cases hx : x = 0
  · simp [FieldData.chi, hx]
  · by_cases hy : y = 0
    · simp [FieldData.chi, hy]
    · obtain ⟨nx, hnx⟩ := generator_surj D hx
      obtain ⟨ny, hny⟩ := generator_surj D hy
      have hxy_pow : D.gen ^ (nx + ny) = x * y := by rw [pow_add, hnx, hny]
      rw [chi_eq_of_pow D α (mul_ne_zero hx hy) hxy_pow,
        chi_eq_of_pow D α hx hnx, chi_eq_of_pow D α hy hny, ← Complex.exp_add]
      congr 1; push_cast; ring

lemma chi_one (D : FieldData) (α : D.Lab) : D.chi α 1 = 1 := by
  rw [chi_eq_of_pow D α one_ne_zero (pow_zero D.gen)]; simp

lemma chi_zero_lab (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.chi 0 x = 1 := by
  simp [FieldData.chi, hx]

lemma chi_conj (D : FieldData) (α : D.Lab) (x : D.Fq) : starRingEnd ℂ (D.chi α x) = D.chi (-α) x := by
  by_cases hx : x = 0
  · simp [FieldData.chi, hx]
  · have hq : 1 < D.q := D.one_lt_q
    have hnorm : ‖D.chi α x‖ = 1 := by
      simp only [FieldData.chi, if_neg hx]
      have har : 2 * Real.pi * Complex.I * ↑(ZMod.val α * D.dlog x) / ((D.q - 1 : ℕ) : ℂ) =
          ↑((2 * Real.pi * (ZMod.val α * D.dlog x : ℕ) / ((D.q - 1 : ℕ) : ℝ)) : ℝ) * Complex.I := by
        push_cast; ring
      rw [har, Complex.norm_exp_ofReal_mul_I]
    have hmul : D.chi (-α) x * D.chi α x = 1 := by
      rw [← chi_add, neg_add_cancel, chi_zero_lab D hx]
    have hmul' : starRingEnd ℂ (D.chi α x) * D.chi α x = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
    have hne : D.chi α x ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
    exact mul_right_cancel₀ hne (hmul'.trans hmul.symm)

lemma chi_inv (D : FieldData) (α : D.Lab) {x : D.Fq} (hx : x ≠ 0) : D.chi α x⁻¹ = D.chi (-α) x := by
  have h1 : D.chi α x⁻¹ * D.chi α x = 1 := by rw [← chi_mul, inv_mul_cancel₀ hx, chi_one]
  have h2 : D.chi (-α) x * D.chi α x = 1 := by rw [← chi_add, neg_add_cancel, chi_zero_lab D hx]
  exact mul_right_cancel₀ (fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1) (h1.trans h2.symm)

lemma chi_neg_one_sq (D : FieldData) (α : D.Lab) : D.chi α (-1) * D.chi α (-1) = 1 := by
  rw [← chi_mul, neg_one_mul, neg_neg, chi_one]

lemma chi_neg_one_symm (D : FieldData) (α : D.Lab) : D.chi (-α) (-1) = D.chi α (-1) := by
  have hsq := chi_neg_one_sq D α
  have hne : D.chi α (-1) ≠ 0 := fun h => by rw [h, zero_mul] at hsq; exact zero_ne_one hsq
  have h2 := chi_add D α (-α) (-1)
  rw [add_neg_cancel, chi_zero_lab D (neg_ne_zero.mpr one_ne_zero), mul_comm] at h2
  exact mul_right_cancel₀ hne (h2.symm.trans hsq.symm)

lemma chi_neg_one_eq (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    D.chi α (-1) = if (D.p != 2) && (α.val.testBit 0) then -1 else 1 := by
  by_cases hp2 : D.p = 2
  · have hp0 : ((D.p : ℕ) : D.Fq) = 0 := by
      rw [← map_natCast (algebraMap (ZMod D.p) D.Fq) D.p, ZMod.natCast_self, map_zero]
    have h2zero : (2 : D.Fq) = 0 := by simpa [hp2] using hp0
    have hm1 : (-1 : D.Fq) = 1 := calc (-1 : D.Fq) = -1 + 2 := by rw [h2zero, add_zero]
      _ = 1 := by ring
    rw [hm1, chi_eq_of_pow D α one_ne_zero (pow_zero D.gen)]
    simp [hp2]
  · have hp_odd : D.p % 2 = 1 := D.hp.eq_two_or_odd.resolve_left hp2
    have hq_odd : D.q % 2 = 1 := by
      change (D.p ^ D.r) % 2 = 1; rw [Nat.pow_mod, hp_odd, one_pow]; decide
    let m := (D.q - 1) / 2
    have hm_lt : m < orderOf D.gen := by rw [gen_order]; omega
    have hx_ne1 : D.gen ^ m ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) hm_lt
    have hx_sq : (D.gen ^ m) ^ 2 = 1 := by
      rw [← pow_mul, show m * 2 = D.q - 1 by omega, ← gen_order, pow_orderOf_eq_one]
    have hx_neg1 : D.gen ^ m = -1 := by
      have hfac : (D.gen ^ m - 1) * (D.gen ^ m + 1) = 0 := by linear_combination hx_sq
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact absurd (sub_eq_zero.mp h0) hx_ne1
      · exact eq_neg_of_add_eq_zero_left h0
    rw [chi_eq_of_pow D α (neg_ne_zero.mpr one_ne_zero) hx_neg1]
    have hq0 : ((D.q - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm2 : ((2 * m : ℕ) : ℂ) = ((D.q - 1 : ℕ) : ℂ) := by
      exact_mod_cast (by omega : 2 * m = D.q - 1)
    have h_mul : 2 * Real.pi * Complex.I * ((α.val * m : ℕ) : ℂ) / ((D.q - 1 : ℕ) : ℂ) =
        (α.val : ℂ) * (Real.pi * Complex.I) := by
      calc 2 * Real.pi * Complex.I * ((α.val * m : ℕ) : ℂ) / ((D.q - 1 : ℕ) : ℂ)
          = (α.val : ℂ) * (Real.pi * Complex.I) * ((2 * m : ℕ) : ℂ) / ((D.q - 1 : ℕ) : ℂ) := by
              push_cast; ring
        _ = (α.val : ℂ) * (Real.pi * Complex.I) := by rw [hm2]; field_simp [hq0]
    rw [h_mul, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    simp only [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one α.val with hpar | hpar
    · rw [if_neg (by simp [hpar])]; exact Even.neg_one_pow (Nat.even_iff.mpr hpar)
    · rw [if_pos (by simp [hp2, hpar])]; exact Odd.neg_one_pow (Nat.odd_iff.mpr hpar)

lemma psi_add (D : FieldData) (x y : D.Fq) : D.psi (x + y) = D.psi x * D.psi y := by
  have : NeZero D.p := ⟨D.hp.ne_zero⟩
  unfold FieldData.psi
  rw [map_add]
  have hm : (Algebra.trace (ZMod D.p) D.Fq x + Algebra.trace (ZMod D.p) D.Fq y).val ≡
      (Algebra.trace (ZMod D.p) D.Fq x).val + (Algebra.trace (ZMod D.p) D.Fq y).val [MOD D.p] := by
    rw [ZMod.val_add]; exact Nat.mod_modEq _ _
  rw [exp_two_pi_I_mod D.hp.pos hm, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma psi_zero (D : FieldData) : D.psi 0 = 1 := by simp [FieldData.psi]

lemma psi_conj (D : FieldData) (x : D.Fq) : starRingEnd ℂ (D.psi x) = D.psi (-x) := by
  have hnorm : ‖D.psi x‖ = 1 := by
    unfold FieldData.psi
    have har : 2 * Real.pi * Complex.I * ↑(Algebra.trace (ZMod D.p) D.Fq x).val / ↑D.p =
        ↑((2 * Real.pi * ((Algebra.trace (ZMod D.p) D.Fq x).val : ℕ) / (D.p : ℝ)) : ℝ) * Complex.I := by
      push_cast; ring
    rw [har, Complex.norm_exp_ofReal_mul_I]
  have hmul : D.psi (-x) * D.psi x = 1 := by rw [← psi_add, neg_add_cancel, psi_zero]
  have hmul' : starRingEnd ℂ (D.psi x) * D.psi x = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  exact mul_right_cancel₀ (fun h0 => by rw [h0, norm_zero] at hnorm; norm_num at hnorm) (hmul'.trans hmul.symm)

lemma chi_sum_ne_zero (D : FieldData) (α : D.Lab) (hα : α ≠ 0) :
    ∑ t : D.Fq with t ≠ 0, D.chi α t = 0 := by
  have hq : 1 < D.q := D.one_lt_q
  have : NeZero (D.q - 1) := ⟨by omega⟩
  have hg0 : D.gen ≠ 0 := by intro h0; have h1 := gen_order D; rw [h0, orderOf_zero] at h1; omega
  have hchi_ne1 : D.chi α D.gen ≠ 1 := by
    rw [chi_eq_of_pow D α hg0 (pow_one D.gen), mul_one]; intro h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have hq0 : ((D.q - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have h2pi_eq : 2 * Real.pi * Complex.I * (α.val : ℂ) = k * ((D.q - 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have : 2 * Real.pi * Complex.I * (α.val : ℂ) / ((D.q - 1 : ℕ) : ℂ) = k * (2 * Real.pi * Complex.I) := hk
      calc 2 * Real.pi * Complex.I * (α.val : ℂ)
          = (2 * Real.pi * Complex.I * (α.val : ℂ) / ((D.q - 1 : ℕ) : ℂ)) * ((D.q - 1 : ℕ) : ℂ) := by
            field_simp [hq0]
        _ = k * ((D.q - 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by rw [this]; ring
    have hk_eq : (α.val : ℂ) = k * ((D.q - 1 : ℕ) : ℂ) := by
      exact mul_left_cancel₀ h2pi (by linear_combination h2pi_eq)
    have hZ : (α.val : ℤ) = k * (D.q - 1 : ℕ) := by
      have := congrArg Complex.re hk_eq; norm_cast at this
    have hnat : D.q - 1 ∣ α.val := Int.natCast_dvd_natCast.mp ⟨k, by linarith⟩
    exact hα ((ZMod.val_eq_zero α).mp (Nat.eq_zero_of_dvd_of_lt hnat (ZMod.val_lt α)))
  have hshift : D.chi α D.gen * ∑ t : D.Fq with t ≠ 0, D.chi α t =
      ∑ t : D.Fq with t ≠ 0, D.chi α t := by
    rw [Finset.mul_sum]; simp_rw [← chi_mul]
    refine Finset.sum_nbij (fun t => D.gen * t) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact mul_ne_zero hg0 ht
    · intro t1 _ t2 _ h; exact mul_left_cancel₀ hg0 h
    · intro y hy; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨D.gen⁻¹ * y, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact mul_ne_zero (inv_ne_zero hg0) hy
      · dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hg0, one_mul]
    · intro _ _; rfl
  exact (mul_eq_zero.mp (by linear_combination hshift : (D.chi α D.gen - 1) * _ = 0)).resolve_left
    (sub_ne_zero.mpr hchi_ne1)

lemma gauss_conj (D : FieldData) (δ : D.Lab) :
    starRingEnd ℂ (D.gauss δ) = D.chi δ (-1) * D.gauss (-δ) := by
  unfold FieldData.gauss FieldData.gaussG
  simp only [one_mul, map_sum, map_mul, chi_conj, psi_conj]
  rw [Finset.mul_sum]
  refine Finset.sum_nbij (fun x => -x) (fun x hx => by simpa using hx)
    (fun _ _ _ _ h => neg_inj.mp h) (fun y hy => ⟨-y, by simpa using hy, neg_neg y⟩) (fun x _ => ?_)
  rw [← chi_neg_one_symm D δ, ← mul_assoc, ← chi_mul, neg_one_mul, neg_neg]

lemma psModel_wGL_apply (D : FieldData) (α β : D.Lab) (y x : Option D.Fq) :
    D.psModel α β (wGL D : Matrix (Fin 2) (Fin 2) D.Fq) y x =
      match x with
      | none => if y = some 0 then 1 else 0
      | some z => if z = 0 then (if y = none then 1 else 0)
                  else if y = some z⁻¹ then D.chi α z * D.chi β (-z⁻¹) else 0 := by
  simp only [FieldData.psModel, wGL, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add, div_one, one_div, chi_one, mul_one]
  cases x with
  | none => simp [chi_one]
  | some z =>
    by_cases hz : z = 0
    · simp [hz]
    · dsimp only; rw [if_pos hz, if_neg hz, div_eq_mul_inv, zero_sub, neg_one_mul]

lemma matEntry_eq_sum_conj_mulVec {X : Type} [Fintype X] (M : Matrix X X ℂ) (u v : X → ℂ) :
    matEntry M u v = ∑ x, starRingEnd ℂ (u x) * (M *ᵥ v) x := by
  simp only [matEntry, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

lemma sum_BBas_inr_single {D : FieldData} {γ : D.Lab} (δ : D.BBas (.inr γ))
    (f : D.BBas (.inr γ) → ℂ) (h0 : ∀ P, P ≠ δ → f P = 0) :
    ∑ P : D.BBas (.inr γ), f P = f δ :=
  Fintype.sum_eq_single δ h0

lemma sqrt_mul_isqrt (m : ℕ) (hm : 0 < m) : (Real.sqrt m : ℂ) * FieldData.isqrt m = 1 := by
  simp only [FieldData.isqrt, Complex.ofReal_inv]
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hm)))

lemma nat_mul_isqrt_sq (m : ℕ) (hm : 0 < m) :
    (m : ℂ) * (FieldData.isqrt m * FieldData.isqrt m) = 1 := by
  simp only [FieldData.isqrt, Complex.ofReal_inv]
  have hsq : (Real.sqrt m : ℂ) * Real.sqrt m = (m : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg m)
  rw [← mul_inv, hsq]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')

lemma wVec_ne_eval_zero (D : FieldData) (α β : D.Lab) (hne : α ≠ β) : D.wVec α β (some 0) = 0 := by
  unfold FieldData.wVec FieldData.vT
  simp only [mul_zero, psi_zero, map_one, mul_one]
  have hsub : β - α ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsum : ∑ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0),
      D.chi β t * D.chi (-α) t * FieldData.isqrt D.q =
      FieldData.isqrt D.q * ∑ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0), D.chi (β - α) t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [sub_eq_add_neg, chi_add]; ring
  rw [hsum, chi_sum_ne_zero D (β - α) hsub, mul_zero, mul_zero]

lemma case3c_matEntry (D : FieldData) (hq : 2 < D.q) (α β : D.Lab) (hne : β ≠ α) :
    (Real.sqrt (((D.q + 1 : ℕ) : ℝ) * D.q / (1 * 1 * (D.q - 1 : ℕ) * (D.q + 1))) : ℂ) *
      matEntry (D.psModel β α (wGL D : Matrix (Fin 2) (Fin 2) D.Fq)) (D.psVec α (some none)) (D.wVec α β) =
    zeta D α β := by
  have hmw : ∀ y : Option D.Fq,
      (∑ x : Option D.Fq, D.psModel β α (wGL D : Matrix (Fin 2) (Fin 2) D.Fq) y x * D.wVec α β x) =
      match y with
      | none => 0
      | some z => if z = 0 then 0 else D.chi α (-1) * D.chi (α - β) z * D.wVec α β (some z⁻¹) := by
    intro y
    rw [Fintype.sum_option]
    have hwn : D.wVec α β none = 0 := by simp [FieldData.wVec, FieldData.vT]
    rw [hwn, mul_zero, zero_add]
    simp only [psModel_wGL_apply]
    cases y with
    | none =>
      rw [Finset.sum_eq_single (0 : D.Fq)]
      · simp [wVec_ne_eval_zero D α β hne.symm]
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    | some z =>
      dsimp only
      by_cases hz : z = 0
      · subst hz; simp only
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x = 0
        · simp [hx]
        · simp [hx, Ne.symm hx]
      · rw [if_neg hz, Finset.sum_eq_single z⁻¹]
        · have hz1 : z⁻¹ ≠ 0 := inv_ne_zero hz
          simp only [if_neg hz1, inv_inv, ↓reduceIte]
          have hchi : D.chi β z⁻¹ * D.chi α (-z) = D.chi α (-1) * D.chi (α - β) z := by
            rw [neg_eq_neg_one_mul, chi_mul, chi_inv D β hz, sub_eq_add_neg, chi_add]; ring
          rw [hchi]
        · intro x _ hx
          by_cases hx0 : x = 0
          · simp [hx0]
          · have hne' : z ≠ x⁻¹ := fun h => hx (by rw [h, inv_inv])
            simp [hx0, hne']
        · intro h; exact absurd (Finset.mem_univ _) h
  rw [matEntry_eq_sum_conj_mulVec]
  simp only [Matrix.mulVec, dotProduct, hmw]
  rw [Fintype.sum_option]
  have hnone0 : starRingEnd ℂ (D.psVec α (some none) none) * 0 = 0 := mul_zero _
  rw [hnone0, zero_add]
  have hsum_z : ∑ z : D.Fq, starRingEnd ℂ (D.psVec α (some none) (some z)) *
      (if z = 0 then 0 else D.chi α (-1) * D.chi (α - β) z * D.wVec α β (some z⁻¹)) =
      (D.q - 1 : ℂ) * FieldData.isqrt D.q * FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q *
        D.chi α (-1) * starRingEnd ℂ (D.gauss (α - β)) := by
    have hsplit : (∑ z : D.Fq, starRingEnd ℂ (D.psVec α (some none) (some z)) *
          (if z = 0 then 0 else D.chi α (-1) * D.chi (α - β) z * D.wVec α β (some z⁻¹))) =
        ∑ z ∈ Finset.univ.filter (fun z : D.Fq => z ≠ 0),
          starRingEnd ℂ (D.psVec α (some none) (some z)) *
            (D.chi α (-1) * D.chi (α - β) z * D.wVec α β (some z⁻¹)) := by
      have hs := Finset.sum_add_sum_compl (Finset.univ.filter (fun z : D.Fq => z ≠ 0))
        (fun z : D.Fq => starRingEnd ℂ (D.psVec α (some none) (some z)) *
          (if z = 0 then 0 else D.chi α (-1) * D.chi (α - β) z * D.wVec α β (some z⁻¹)))
      have hcomp : (Finset.univ.filter (fun z : D.Fq => z ≠ 0))ᶜ = {0} := by ext z; simp
      rw [hcomp, Finset.sum_singleton, if_pos rfl, mul_zero, add_zero] at hs
      rw [← hs]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [if_neg (Finset.mem_filter.mp hz).2]
    rw [hsplit]
    have hterm : ∀ z ∈ Finset.univ.filter (fun z : D.Fq => z ≠ 0),
        starRingEnd ℂ (D.psVec α (some none) (some z)) *
          (D.chi α (-1) * D.chi (α - β) z * D.wVec α β (some z⁻¹)) =
        FieldData.isqrt D.q * FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q *
          D.chi α (-1) * starRingEnd ℂ (D.gauss (α - β)) := by
      intro z hz
      have hz0 : z ≠ 0 := (Finset.mem_filter.mp hz).2
      simp only [FieldData.psVec, FieldData.wVec, FieldData.vT]
      have hsub_sum : ∑ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0),
          D.chi β t * D.chi (-α) t * (FieldData.isqrt D.q * starRingEnd ℂ (D.psi (t * z⁻¹))) =
          FieldData.isqrt D.q * D.chi (β - α) z * starRingEnd ℂ (D.gauss (α - β)) := by
        unfold FieldData.gauss FieldData.gaussG
        simp only [one_mul, map_sum, map_mul, chi_conj, neg_sub]
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun t => t * z⁻¹) ?_ ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact mul_ne_zero ht (inv_ne_zero hz0)
        · intro t1 _ t2 _ h; exact mul_right_cancel₀ (inv_ne_zero hz0) h
        · intro u hu; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          refine ⟨u * z, by simpa using mul_ne_zero hu hz0, ?_⟩
          show (u * z) * z⁻¹ = u
          rw [mul_assoc, mul_inv_cancel₀ hz0, mul_one]
        · intro t _
          have hchi_t : D.chi β t * D.chi (-α) t = D.chi (β - α) (t * z⁻¹) * D.chi (β - α) z := by
            rw [← chi_mul, show t * z⁻¹ * z = t by rw [mul_assoc, inv_mul_cancel₀ hz0, mul_one]]
            rw [sub_eq_add_neg, chi_add]
          rw [hchi_t]; ring
      rw [hsub_sum]
      have hc1 : D.chi (α - β) z * D.chi (β - α) z = 1 := by
        rw [← chi_add, sub_add_sub_cancel, sub_self, chi_zero_lab D hz0]
      have hconj_isqrt : ∀ r : ℝ, starRingEnd ℂ (FieldData.isqrt r) = FieldData.isqrt r := fun r =>
        Complex.conj_ofReal _
      have hq1_r : (D.q : ℝ) - 1 = ((D.q - 1 : ℕ) : ℝ) := by push_cast [show 1 ≤ D.q by omega]; rfl
      rw [hconj_isqrt, hq1_r]
      calc FieldData.isqrt D.q * (D.chi α (-1) * D.chi (α - β) z *
              (FieldData.isqrt (D.q - 1 : ℕ) * (FieldData.isqrt D.q * D.chi (β - α) z *
                starRingEnd ℂ (D.gauss (α - β)))))
          = FieldData.isqrt D.q * FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q *
              D.chi α (-1) * (D.chi (α - β) z * D.chi (β - α) z) * starRingEnd ℂ (D.gauss (α - β)) := by ring
        _ = FieldData.isqrt D.q * FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q *
              D.chi α (-1) * starRingEnd ℂ (D.gauss (α - β)) := by rw [hc1, mul_one]
    have hconst := Finset.sum_congr rfl hterm
    have hcard : (Finset.univ.filter (fun z : D.Fq => z ≠ 0)).card = D.q - 1 := by
      have hs := Finset.card_add_card_compl (Finset.univ.filter (fun z : D.Fq => z ≠ 0))
      have hcomp : (Finset.univ.filter (fun z : D.Fq => z ≠ 0))ᶜ = {0} := by ext z; simp
      rw [hcomp, Finset.card_singleton, card_Fq] at hs
      omega
    rw [hconst, Finset.sum_const, hcard, nsmul_eq_mul]
    have hq1 : ((D.q - 1 : ℕ) : ℂ) = (D.q : ℂ) - 1 := by push_cast [show 1 ≤ D.q by omega]; rfl
    rw [hq1]; ring
  rw [hsum_z, gauss_conj]
  have hchi_tot : D.chi α (-1) * D.chi (α - β) (-1) = D.chi β (-1) := by
    rw [← chi_neg_one_symm D (α - β), neg_sub, ← chi_add, add_sub_cancel]
  have hq_pos : (0 : ℝ) < D.q := by positivity
  have hqp1_pos : (0 : ℝ) < D.q + 1 := by positivity
  have hpre_r : Real.sqrt (((D.q + 1 : ℕ) : ℝ) * D.q / (1 * 1 * (D.q - 1 : ℕ) * (D.q + 1))) =
      Real.sqrt D.q * (Real.sqrt (D.q - 1 : ℕ))⁻¹ := by
    push_cast
    rw [one_mul, one_mul, mul_comm (D.q + 1 : ℝ) D.q, mul_div_mul_right _ _ hqp1_pos.ne',
      Real.sqrt_div hq_pos.le, div_eq_mul_inv]
  rw [hpre_r]
  have hsq_m : ((D.q - 1 : ℕ) : ℂ) * (FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt (D.q - 1 : ℕ)) = 1 :=
    nat_mul_isqrt_sq (D.q - 1) (by omega)
  have hqm1_c : (D.q : ℂ) - 1 = ((D.q - 1 : ℕ) : ℂ) := by push_cast [show 1 ≤ D.q by omega]; rfl
  unfold zeta
  rw [show -(α - β) = β - α by ring]
  calc ((Real.sqrt D.q * (Real.sqrt (D.q - 1 : ℕ))⁻¹ : ℝ) : ℂ) *
          ((D.q - 1 : ℂ) * FieldData.isqrt D.q * FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q *
            D.chi α (-1) * (D.chi (α - β) (-1) * D.gauss (β - α)))
      = ((Real.sqrt D.q : ℂ) * FieldData.isqrt D.q) *
          (((D.q - 1 : ℕ) : ℂ) * (FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt (D.q - 1 : ℕ))) *
          ((D.chi α (-1) * D.chi (α - β) (-1)) * D.gauss (β - α) * FieldData.isqrt D.q) := by
          simp only [FieldData.isqrt, hqm1_c, Complex.ofReal_inv]; push_cast; ring
    _ = 1 * 1 * (D.chi β (-1) * D.gauss (β - α) * FieldData.isqrt D.q) := by
          rw [sqrt_mul_isqrt D.q (by omega), hsq_m, hchi_tot]
    _ = D.chi β (-1) * D.gauss (β - α) / (Real.sqrt D.q : ℂ) := by
          simp only [FieldData.isqrt, one_mul, div_eq_mul_inv, Complex.ofReal_inv]

lemma A70_case4c (D : FieldData) (hq : 2 < D.q) (α β : D.Lab) (hlt : β.val < α.val) :
    A70 D (.inr (α + β)) (.inl (α, β)) (.inl (α, β)) true (.inr (.inr (.inl ⟨(β, α), hlt⟩))) =
      zeta D α β := by
  rw [A70.eq_def, if_pos rfl]; dsimp only
  have hB1 : Fintype.card (D.BBas (.inr (α + β))) = D.q - 1 := ZMod.card _
  have hB2 : Fintype.card (D.BBas (.inl (α, β))) = 1 := Fintype.card_unit
  have hbas : Fintype.card (D.Bas (.inr (.inr (.inl ⟨(β, α), hlt⟩)))) = D.q + 1 := by
    change Fintype.card (Option (Option D.Lab)) = D.q + 1
    rw [Fintype.card_option, Fintype.card_option, ZMod.card]; omega
  rw [hbas, hB1, hB2]
  have hne : (α, β) ≠ (β, α) := fun h => absurd (congrArg ZMod.val (congrArg Prod.fst h)) hlt.ne'
  rw [sum_BBas_inr_single (β : D.BBas (.inr (α + β))) _ (fun (P : D.Lab) hP => by
    have hneP : (α, β) ≠ (α + β - P, P) := fun h => hP (congrArg Prod.snd h).symm
    simp [utwW, hneP])]
  dsimp only [tLab, utwW]
  rw [show (α + β - β, β) = (α, β) by ext <;> [ring; rfl]]
  simp only [↓reduceIte, map_one, mul_one, one_mul, Rent, labMu, if_neg hne,
    show α + β = β + α from add_comm α β, FieldData.R, Nat.cast_one]
  rw [show D.psVec α (some (some β)) = D.wVec α β from rfl]
  have hc := case3c_matEntry D hq α β (fun h => absurd (congrArg ZMod.val h) hlt.ne)
  simp only [one_mul] at hc ⊢
  exact hc
end MixedBlockCounterexample

-- Gauss-sum unitarity calculation from dmitry, Apache-2.0, submission
-- 8fb3b05c-efdb-4f81-8b58-831abe7f3e79.
namespace MixedGauss
open GL2QFT FieldData Circuits Supplement AGammaGates
open scoped Matrix ComplexConjugate
private lemma q_pos (D : FieldData) : 0 < D.q := by
  have := D.one_lt_q
  omega

private lemma q_sq_sub_one_eq_mul (D : FieldData) :
    D.q ^ 2 - 1 = (D.q + 1) * (D.q - 1) := by
  have hq := D.one_lt_q
  zify [hq.le, show 1 ≤ D.q ^ 2 by nlinarith]
  ring

private lemma finrank_fq (D : FieldData) : Module.finrank (ZMod D.p) D.Fq = D.r := by
  have h := (AdjoinRoot.powerBasis' D.f_monic).finrank
  rwa [AdjoinRoot.powerBasis'_dim, D.f_deg] at h

private lemma finrank_fq2 (D : FieldData) : Module.finrank D.Fq D.Fq2 = 2 := by
  have h := (AdjoinRoot.powerBasis' D.F_monic).finrank
  rwa [AdjoinRoot.powerBasis'_dim, D.F_deg] at h

private lemma card_fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod D.p) (V := D.Fq),
    Nat.card_zmod, finrank_fq, FieldData.q]

private lemma natCard_fq (D : FieldData) : Nat.card D.Fq = D.q := by
  rw [← Fintype.card_eq_nat_card, card_fq]

private lemma fq_isDomain (D : FieldData) : IsDomain D.Fq :=
  AdjoinRoot.isDomain_of_prime D.f_irr.prime

private lemma field_div_eq_one_iff_eq {K : Type*} [Field K] {a b : K} (hb : b ≠ 0) :
    a / b = 1 ↔ a = b := div_eq_one_iff_eq hb

private lemma field_div_eq_div_iff {K : Type*} [Field K] {a b c d : K}
    (hb : b ≠ 0) (hd : d ≠ 0) : a / b = c / d ↔ a * d = c * b := div_eq_div_iff hb hd

private lemma algebraMap_nrm (D : FieldData) (z : D.Fq2) :
    algebraMap D.Fq D.Fq2 (D.nrm z) = z ^ (D.q + 1) := by
  have h := FiniteField.algebraMap_norm_eq_pow_sum D.Fq D.Fq2 z
  rw [finrank_fq2, natCard_fq, Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [FieldData.nrm, add_comm] using h

private lemma algebraMap_gen (D : FieldData) :
    algebraMap D.Fq D.Fq2 D.gen = D.h ^ (D.q + 1) := by
  simpa [FieldData.gen, FieldData.nrm] using algebraMap_nrm D D.h

private lemma orderOf_gen (D : FieldData) : orderOf D.gen = D.q - 1 := by
  have hinj : Function.Injective (algebraMap D.Fq D.Fq2) :=
    FaithfulSMul.algebraMap_injective D.Fq D.Fq2
  have h1 : orderOf D.gen = orderOf ((algebraMap D.Fq D.Fq2).toMonoidHom D.gen) :=
    (orderOf_injective (algebraMap D.Fq D.Fq2).toMonoidHom hinj D.gen).symm
  rw [h1, RingHom.toMonoidHom_eq_coe, RingHom.coe_monoidHom_mk]
  change orderOf (algebraMap D.Fq D.Fq2 D.gen) = D.q - 1
  rw [algebraMap_gen, orderOf_pow' D.h (by omega), D.h_order]
  change (D.q ^ 2 - 1) / Nat.gcd (D.q ^ 2 - 1) (D.q + 1) = D.q - 1
  rw [q_sq_sub_one_eq_mul, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by omega)]

private lemma gen_ne_zero (D : FieldData) : D.gen ≠ 0 := by
  intro hz
  have h1 := orderOf_gen D
  rw [hz, orderOf_zero] at h1
  have hq := D.one_lt_q
  omega

private lemma exists_gen_pow (D : FieldData) {x : D.Fq} (hx : x ≠ 0) :
    ∃ n : ℕ, D.gen ^ n = x := by
  let gu : D.Fqˣ := Units.mk0 D.gen (gen_ne_zero D)
  let xu : D.Fqˣ := Units.mk0 x hx
  have hord : orderOf gu = D.q - 1 := by
    rw [← orderOf_units, show (gu : D.Fq) = D.gen from rfl, orderOf_gen]
  have hcard : Nat.card D.Fqˣ = D.q - 1 := by rw [Nat.card_units, natCard_fq]
  have htop : Subgroup.zpowers gu = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
  obtain ⟨k, hk⟩ := htop ▸ Subgroup.mem_top xu
  have hq : 1 < D.q := D.one_lt_q
  have hpos : (0 : ℤ) < orderOf gu := by rw [hord]; omega
  let m : ℕ := Int.toNat (k % (orderOf gu : ℤ))
  have hm : (m : ℤ) = k % (orderOf gu : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')
  refine ⟨m, ?_⟩
  have hn : gu ^ m = xu := by
    rw [← zpow_natCast, hm]
    calc gu ^ (k % (orderOf gu : ℤ))
        = gu ^ (k % (orderOf gu : ℤ)) * (gu ^ (orderOf gu : ℤ)) ^ (k / (orderOf gu : ℤ)) := by
            rw [zpow_natCast, pow_orderOf_eq_one gu, one_zpow, mul_one]
      _ = gu ^ (k % (orderOf gu : ℤ) + (orderOf gu : ℤ) * (k / (orderOf gu : ℤ))) := by
            rw [← zpow_mul, ← zpow_add]
      _ = gu ^ k := by rw [Int.emod_add_mul_ediv]
      _ = xu := hk
  exact congrArg Units.val hn

private lemma gen_pow_dlog (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.gen ^ D.dlog x = x := by
  have h := exists_gen_pow D hx
  simpa [FieldData.dlog, dif_pos h] using Nat.find_spec h

private lemma dlog_modEq_of_pow (D : FieldData) {x : D.Fq} (hx : x ≠ 0) {n : ℕ}
    (hn : D.gen ^ n = x) : D.dlog x ≡ n [MOD (D.q - 1)] := by
  let gu : D.Fqˣ := Units.mk0 D.gen (gen_ne_zero D)
  have hpow : gu ^ D.dlog x = gu ^ n := by ext; simp [gu, gen_pow_dlog D hx, hn]
  have hord : orderOf gu = D.q - 1 := by
    rw [← orderOf_units, show (gu : D.Fq) = D.gen from rfl, orderOf_gen]
  rwa [pow_eq_pow_iff_modEq, hord] at hpow

private lemma dlog_one (D : FieldData) : D.dlog 1 = 0 := by
  have h := exists_gen_pow D (one_ne_zero : (1 : D.Fq) ≠ 0)
  simp only [FieldData.dlog, dif_pos h]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h (pow_zero D.gen))

private lemma dlog_gen (D : FieldData) (hq : 2 < D.q) : D.dlog D.gen = 1 := by
  have hne := gen_ne_zero D
  have h := exists_gen_pow D hne
  have hle : Nat.find h ≤ 1 := Nat.find_min' h (pow_one D.gen)
  have hne0 : Nat.find h ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec h
    rw [h0, pow_zero] at hspec
    have hord := orderOf_gen D
    rw [← hspec, orderOf_one] at hord
    change 1 = D.p ^ D.r - 1 at hord
    rw [← FieldData.q] at hord
    omega
  simp only [FieldData.dlog, dif_pos h]
  omega

private lemma exp_two_pi_I_div_eq_of_modEq {n a b : ℕ} (hn : n ≠ 0) (h : a ≡ b [MOD n]) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (n : ℂ)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp h
  have hbc : (b : ℂ) = (a : ℂ) + (k : ℂ) * (n : ℂ) := by
    have := congrArg (fun t : ℤ => (t : ℂ)) hk
    push_cast at this
    linear_combination this
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-k, ?_⟩
  rw [hbc]
  field_simp
  push_cast
  ring

private lemma chi_zero_right (D : FieldData) (α : D.Lab) : D.chi α 0 = 0 := by simp [FieldData.chi]

private lemma chi_one_right (D : FieldData) (α : D.Lab) : D.chi α 1 = 1 := by simp [FieldData.chi, dlog_one]

private lemma chi_zero_left (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.chi 0 x = 1 := by
  simp [FieldData.chi, hx]

private lemma chi_mul (D : FieldData) (α : D.Lab) (x y : D.Fq) :
    D.chi α (x * y) = D.chi α x * D.chi α y := by
  by_cases hx : x = 0
  · subst hx; simp [chi_zero_right]
  by_cases hy : y = 0
  · subst hy; simp [chi_zero_right]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [FieldData.chi, if_neg hx, if_neg hy, if_neg hxy, ← Complex.exp_add]
  have hmod : D.dlog (x * y) ≡ D.dlog x + D.dlog y [MOD (D.q - 1)] :=
    dlog_modEq_of_pow D hxy (by rw [pow_add, gen_pow_dlog D hx, gen_pow_dlog D hy])
  have hmod' : α.val * D.dlog (x * y) ≡ α.val * D.dlog x + α.val * D.dlog y [MOD (D.q - 1)] := by
    simpa [mul_add] using hmod.mul_left α.val
  have hq : D.q - 1 ≠ 0 := by have := D.one_lt_q; omega
  rw [exp_two_pi_I_div_eq_of_modEq hq hmod']
  congr 1; push_cast; ring

private lemma chi_add_lab (D : FieldData) (α β : D.Lab) (x : D.Fq) :
    D.chi (α + β) x = D.chi α x * D.chi β x := by
  by_cases hx : x = 0
  · subst hx; simp [chi_zero_right]
  simp only [FieldData.chi, if_neg hx, ← Complex.exp_add]
  have hmod : (α + β).val ≡ α.val + β.val [MOD (D.q - 1)] := by
    rw [ZMod.val_add]; exact Nat.mod_modEq _ _
  have hmod' : (α + β).val * D.dlog x ≡ α.val * D.dlog x + β.val * D.dlog x [MOD (D.q - 1)] := by
    simpa [add_mul] using hmod.mul_right (D.dlog x)
  have hq : D.q - 1 ≠ 0 := by have := D.one_lt_q; omega
  rw [exp_two_pi_I_div_eq_of_modEq hq hmod']
  congr 1; push_cast; ring

private lemma chi_norm (D : FieldData) (α : D.Lab) {x : D.Fq} (hx : x ≠ 0) : ‖D.chi α x‖ = 1 := by
  simp only [FieldData.chi, if_neg hx]
  have heq : (2 * Real.pi * Complex.I * ((α.val * D.dlog x : ℕ) : ℂ) / ((D.q - 1 : ℕ) : ℂ)) =
      ((2 * Real.pi * ((α.val * D.dlog x : ℕ) : ℝ) / ((D.q - 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq]; exact Complex.norm_exp_ofReal_mul_I _

private lemma chi_ne_zero (D : FieldData) (α : D.Lab) {x : D.Fq} (hx : x ≠ 0) : D.chi α x ≠ 0 := by
  simp [FieldData.chi, hx, Complex.exp_ne_zero]

private lemma chi_neg_lab (D : FieldData) (α : D.Lab) (x : D.Fq) :
    D.chi (-α) x = star (D.chi α x) := by
  by_cases hx : x = 0
  · subst hx; simp [chi_zero_right]
  have h1 : D.chi (-α) x * D.chi α x = 1 := by rw [← chi_add_lab, neg_add_cancel, chi_zero_left D hx]
  have h2 : star (D.chi α x) * D.chi α x = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', chi_norm D α hx, Complex.ofReal_one, one_pow]
  exact mul_right_cancel₀ (chi_ne_zero D α hx) (h1.trans h2.symm)

private lemma chi_inv_right (D : FieldData) (α : D.Lab) (x : D.Fq) :
    D.chi α x⁻¹ = D.chi (-α) x := by
  by_cases hx : x = 0
  · subst hx; simp [chi_zero_right]
  have h1 : D.chi α x⁻¹ * D.chi α x = 1 := by rw [← chi_mul, inv_mul_cancel₀ hx, chi_one_right]
  have h2 : D.chi (-α) x * D.chi α x = 1 := by rw [← chi_add_lab, neg_add_cancel, chi_zero_left D hx]
  exact mul_right_cancel₀ (chi_ne_zero D α hx) (h1.trans h2.symm)

private lemma chi_div (D : FieldData) (α : D.Lab) (x y : D.Fq) :
    D.chi α (x / y) = D.chi α x * D.chi (-α) y := by
  rw [div_eq_mul_inv, chi_mul, chi_inv_right]

private lemma chi_neg_one_sq (D : FieldData) (α : D.Lab) : D.chi α (-1) ^ 2 = 1 := by
  rw [sq, ← chi_mul, neg_mul_neg, one_mul, chi_one_right]

private lemma star_chi_neg_one (D : FieldData) (α : D.Lab) : star (D.chi α (-1)) = D.chi α (-1) := by
  rw [← chi_neg_lab]
  have h1 : D.chi (-α) (-1) * D.chi α (-1) = 1 := by
    rw [← chi_add_lab, neg_add_cancel, chi_zero_left D (neg_ne_zero.mpr one_ne_zero)]
  have h2 : D.chi α (-1) * D.chi α (-1) = 1 := by rw [← sq, chi_neg_one_sq]
  exact mul_right_cancel₀ (chi_ne_zero D α (neg_ne_zero.mpr one_ne_zero)) (h1.trans h2.symm)

private lemma chi_gen_ne_one (D : FieldData) (hq : 2 < D.q) {α : D.Lab} (hα : α ≠ 0) :
    D.chi α D.gen ≠ 1 := by
  have hne := gen_ne_zero D
  simp only [FieldData.chi, if_neg hne, dlog_gen D hq, mul_one]
  intro heq
  rw [Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by omega)] at heq
  have hlt : α.val < D.q - 1 := ZMod.val_lt α
  have hpos : 0 < α.val := by
    rcases Nat.eq_zero_or_pos α.val with h0 | hp
    · exact False.elim (hα ((ZMod.val_eq_zero α).mp h0))
    · exact hp
  exact (Nat.le_of_dvd hpos heq).not_gt hlt

private lemma sum_chi_fq_units (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    ∑ x ∈ Finset.univ.filter (fun x : D.Fq => x ≠ 0), D.chi α x =
      if α = 0 then (D.q : ℂ) - 1 else 0 := by
  split_ifs with hα
  · subst hα
    rw [Finset.sum_congr rfl (fun x hx => chi_zero_left D (Finset.mem_filter.mp hx).2),
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun x : D.Fq => x ≠ 0)).card = D.q - 1 := by
      have hfilt : Finset.univ.filter (fun x : D.Fq => x ≠ 0) =
          Finset.univ \ ({0} : Finset D.Fq) := by ext x; simp
      rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_fq,
        Finset.card_singleton]
    rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]
  · set S := ∑ x ∈ Finset.univ.filter (fun x : D.Fq => x ≠ 0), D.chi α x
    have hmul : D.chi α D.gen * S = S := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => D.gen * x) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ _, mul_ne_zero (gen_ne_zero D) hx.2⟩
      · intro x₁ _ x₂ _ h; exact mul_left_cancel₀ (gen_ne_zero D) h
      · intro y hy; rw [Finset.mem_filter] at hy
        exact ⟨D.gen⁻¹ * y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero (inv_ne_zero (gen_ne_zero D)) hy.2⟩,
          by rw [← mul_assoc, mul_inv_cancel₀ (gen_ne_zero D), one_mul]⟩
      · intro x _; rw [chi_mul]
    have hne : D.chi α D.gen - 1 ≠ 0 := sub_ne_zero.mpr (chi_gen_ne_one D hq hα)
    have h0 : (D.chi α D.gen - 1) * S = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp h0).resolve_left hne

private lemma psi_zero (D : FieldData) : D.psi 0 = 1 := by simp [FieldData.psi]

private lemma psi_add (D : FieldData) (x y : D.Fq) : D.psi (x + y) = D.psi x * D.psi y := by
  simp only [FieldData.psi, map_add, ← Complex.exp_add]
  have hmod : (Algebra.trace (ZMod D.p) D.Fq x + Algebra.trace (ZMod D.p) D.Fq y).val ≡
      (Algebra.trace (ZMod D.p) D.Fq x).val + (Algebra.trace (ZMod D.p) D.Fq y).val [MOD D.p] := by
    rw [ZMod.val_add]; exact Nat.mod_modEq _ _
  rw [exp_two_pi_I_div_eq_of_modEq D.hp.ne_zero hmod]; congr 1; push_cast; ring

private lemma psi_norm (D : FieldData) (x : D.Fq) : ‖D.psi x‖ = 1 := by
  simp only [FieldData.psi]
  have heq : (2 * Real.pi * Complex.I * (((Algebra.trace (ZMod D.p) D.Fq x).val : ℕ) : ℂ) / (D.p : ℂ)) =
      ((2 * Real.pi * (((Algebra.trace (ZMod D.p) D.Fq x).val : ℕ) : ℝ) / (D.p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq]; exact Complex.norm_exp_ofReal_mul_I _

private lemma psi_ne_zero (D : FieldData) (x : D.Fq) : D.psi x ≠ 0 := by simp [FieldData.psi, Complex.exp_ne_zero]

private lemma psi_neg (D : FieldData) (x : D.Fq) : D.psi (-x) = star (D.psi x) := by
  have h1 : D.psi (-x) * D.psi x = 1 := by rw [← psi_add, neg_add_cancel, psi_zero]
  have h2 : star (D.psi x) * D.psi x = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', psi_norm D x, Complex.ofReal_one, one_pow]
  exact mul_right_cancel₀ (psi_ne_zero D x) (h1.trans h2.symm)

private lemma psi_nontrivial (D : FieldData) : ∃ c : D.Fq, D.psi c ≠ 1 := by
  have := fq_isDomain D
  let P : Polynomial D.Fq := ∑ i ∈ Finset.range D.r, Polynomial.X ^ (D.p ^ i)
  have hrm1 : D.r - 1 ∈ Finset.range D.r := Finset.mem_range.mpr (by have := D.hr; omega)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial D.Fq => q.coeff (D.p ^ (D.r - 1))) h0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single (D.r - 1)] at hc
    · simp at hc
    · intro i hi hne; rw [Finset.mem_range] at hi
      have hne_pow : D.p ^ (D.r - 1) ≠ D.p ^ i :=
        fun h => hne (Nat.pow_right_injective D.hp.one_lt h).symm
      simp [hne_pow]
    · intro habs; exact False.elim (habs hrm1)
  have hdeg : P.natDegree < D.q := by
    have hle : P.natDegree ≤ D.p ^ (D.r - 1) := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi; rw [Finset.mem_range] at hi; rw [Polynomial.natDegree_X_pow]
      exact Nat.pow_le_pow_right D.hp.pos (by omega)
    have hlt : D.p ^ (D.r - 1) < D.p ^ D.r :=
      Nat.pow_lt_pow_right D.hp.one_lt (by have := D.hr; omega)
    exact lt_of_le_of_lt hle hlt
  have hcard : P.roots.toFinset.card < Fintype.card D.Fq := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ < D.q := hdeg
      _ = Fintype.card D.Fq := (card_fq D).symm
  obtain ⟨c, hc_mem⟩ : ∃ c : D.Fq, c ∉ P.roots.toFinset := by
    by_contra h; push Not at h
    exact (Finset.card_le_card (fun x _ => h x)).not_gt hcard
  have htr_ne : Algebra.trace (ZMod D.p) D.Fq c ≠ 0 := by
    intro h0
    have hmap := FiniteField.algebraMap_trace_eq_sum_pow (ZMod D.p) D.Fq c
    rw [finrank_fq, Nat.card_zmod, h0, map_zero] at hmap
    have heval : P.eval c = 0 := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_X_pow]; exact hmap.symm
    exact hc_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr heval))
  refine ⟨c, ?_⟩
  simp only [FieldData.psi]
  intro heq
  rw [Complex.exp_two_pi_mul_I_mul_div_eq_one_iff D.hp.ne_zero] at heq
  have : NeZero D.p := ⟨D.hp.ne_zero⟩
  have hval_lt : (Algebra.trace (ZMod D.p) D.Fq c).val < D.p := ZMod.val_lt _
  have hval_pos : 0 < (Algebra.trace (ZMod D.p) D.Fq c).val := by
    rcases Nat.eq_zero_or_pos (Algebra.trace (ZMod D.p) D.Fq c).val with h0 | hp
    · exact False.elim (htr_ne ((ZMod.val_eq_zero _).mp h0))
    · exact hp
  exact (Nat.le_of_dvd hval_pos heq).not_gt hval_lt

private lemma sum_psi_mul (D : FieldData) (b : D.Fq) :
    ∑ x : D.Fq, D.psi (b * x) = if b = 0 then (D.q : ℂ) else 0 := by
  split_ifs with hb
  · subst hb; simp [psi_zero, Finset.sum_const, Finset.card_univ, card_fq]
  · have hbij : ∑ x : D.Fq, D.psi (b * x) = ∑ y : D.Fq, D.psi y :=
      Finset.sum_bij (fun x _ => b * x) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => mul_left_cancel₀ hb h)
        (fun y _ => ⟨b⁻¹ * y, Finset.mem_univ _, by rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]⟩)
        (fun _ _ => rfl)
    rw [hbij]
    obtain ⟨c, hc⟩ := psi_nontrivial D
    set S := ∑ y : D.Fq, D.psi y
    have hshift : D.psi c * S = S := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun y _ => c + y) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => add_left_cancel h) (fun z _ => ⟨z - c, Finset.mem_univ _, add_sub_cancel c z⟩)
        (fun y _ => by rw [psi_add])
    have h0 : (D.psi c - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hc)

private lemma gauss_zero (D : FieldData) : D.gauss 0 = -1 := by
  simp only [FieldData.gauss, FieldData.gaussG, one_mul]
  rw [Finset.sum_congr rfl (fun x hx => by rw [chi_zero_left D (Finset.mem_filter.mp hx).2, one_mul])]
  have hsum : ∑ x : D.Fq, D.psi x = 0 := by simpa using sum_psi_mul D 1
  have hsplit : ∑ x : D.Fq, D.psi x =
      D.psi 0 + ∑ x ∈ Finset.univ.filter (fun x : D.Fq => x ≠ 0), D.psi x := by
    rw [← Finset.add_sum_erase Finset.univ D.psi (Finset.mem_univ 0)]
    congr 1; apply Finset.sum_congr; · ext x; simp [Finset.mem_erase]
    · intro _ _; rfl
  rw [hsplit, psi_zero] at hsum
  linear_combination hsum

private lemma jacobi_neg (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    D.jacobi α (-α) = if α = 0 then (D.q : ℂ) - 2 else -D.chi α (-1) := by
  simp only [FieldData.jacobi]
  split_ifs with hα
  · subst hα
    rw [Finset.sum_congr rfl (fun x hx => by
      have hx' := (Finset.mem_filter.mp hx).2
      rw [chi_zero_left D hx'.1, neg_zero, chi_zero_left D (sub_ne_zero.mpr hx'.2.symm), mul_one])]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : Finset.univ.filter (fun x : D.Fq => x ≠ 0 ∧ x ≠ 1) =
        Finset.univ \ ({0, 1} : Finset D.Fq) := by ext x; simp
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_fq,
      Finset.card_pair (zero_ne_one : (0 : D.Fq) ≠ 1), Nat.cast_sub (by omega), Nat.cast_ofNat]
  · have hsum : ∑ x ∈ Finset.univ.filter (fun x : D.Fq => x ≠ 0 ∧ x ≠ 1),
        D.chi α x * D.chi (-α) (1 - x) =
        ∑ u ∈ Finset.univ.filter (fun u : D.Fq => u ≠ 0 ∧ u ≠ -1), D.chi α u := by
      refine Finset.sum_bij (fun x _ => x / (1 - x)) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_filter] at hx ⊢
        have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.2.symm
        refine ⟨Finset.mem_univ _, div_ne_zero hx.2.1 h1x, ?_⟩
        intro heq; rw [div_eq_iff h1x] at heq
        exact one_ne_zero (by linear_combination heq : (1 : D.Fq) = 0)
      · intro x₁ hx₁ x₂ hx₂ heq; rw [Finset.mem_filter] at hx₁ hx₂
        rw [field_div_eq_div_iff (sub_ne_zero.mpr hx₁.2.2.symm) (sub_ne_zero.mpr hx₂.2.2.symm)] at heq
        linear_combination heq
      · intro u hu; rw [Finset.mem_filter] at hu
        have h1u : 1 + u ≠ 0 := fun h => hu.2.2 (by linear_combination h)
        refine ⟨u / (1 + u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, div_ne_zero hu.2.1 h1u, ?_⟩, ?_⟩
        · intro heq; rw [field_div_eq_one_iff_eq h1u] at heq
          exact one_ne_zero (by linear_combination -heq : (1 : D.Fq) = 0)
        · have hsub : 1 - u / (1 + u) = 1 / (1 + u) := by
            calc 1 - u / (1 + u) = (1 + u) / (1 + u) - u / (1 + u) := by rw [div_self h1u]
              _ = (1 + u - u) / (1 + u) := (sub_div _ _ _).symm
              _ = 1 / (1 + u) := by rw [add_sub_cancel_right]
          rw [hsub, div_div_div_cancel_right₀ h1u, div_one]
      · intro x _; rw [chi_div]
    rw [hsum]
    have hsplit : ∑ u ∈ Finset.univ.filter (fun u : D.Fq => u ≠ 0), D.chi α u =
        D.chi α (-1) + ∑ u ∈ Finset.univ.filter (fun u : D.Fq => u ≠ 0 ∧ u ≠ -1), D.chi α u := by
      have hm1 : (-1 : D.Fq) ∈ Finset.univ.filter (fun u : D.Fq => u ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr one_ne_zero⟩
      rw [← Finset.add_sum_erase _ _ hm1]
      congr 1; apply Finset.sum_congr; · ext u; simp [Finset.mem_erase, and_comm]
      · intro _ _; rfl
    rw [sum_chi_fq_units D hq α, if_neg hα] at hsplit
    linear_combination -hsplit

private lemma gauss_mul_gauss_split (D : FieldData) (α β : D.Lab) :
    D.gauss α * D.gauss β =
      D.chi β (-1) * ∑ x ∈ Finset.univ.filter (fun x : D.Fq => x ≠ 0), D.chi (α + β) x +
      D.jacobi α β * D.gauss (α + β) := by
  simp only [FieldData.gauss, FieldData.gaussG, one_mul, FieldData.jacobi]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let S0 := Finset.univ.filter (fun p : D.Fq × D.Fq => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 = 0)
  let S1 := Finset.univ.filter (fun p : D.Fq × D.Fq => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0)
  have hprod : ∑ x ∈ Finset.univ.filter (fun x : D.Fq => x ≠ 0),
      ∑ y ∈ Finset.univ.filter (fun y : D.Fq => y ≠ 0),
        D.chi α x * D.psi x * (D.chi β y * D.psi y) =
      (∑ p ∈ S0, D.chi α p.1 * D.chi β p.2 * D.psi (p.1 + p.2)) +
      (∑ p ∈ S1, D.chi α p.1 * D.chi β p.2 * D.psi (p.1 + p.2)) := by
    rw [← Finset.sum_product']
    have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.2.2 h1.2.2)
    have hunion : S0 ∪ S1 = Finset.univ.filter (fun x : D.Fq => x ≠ 0) ×ˢ
        Finset.univ.filter (fun y : D.Fq => y ≠ 0) := by
      ext ⟨x, y⟩; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product]; tauto
    rw [← hunion, Finset.sum_union hdisj]
    have hterm : ∀ p : D.Fq × D.Fq,
        D.chi α p.1 * D.psi p.1 * (D.chi β p.2 * D.psi p.2) =
          D.chi α p.1 * D.chi β p.2 * D.psi (p.1 + p.2) := by
      intro p; rw [psi_add]; ring
    simp_rw [hterm]
  rw [hprod]
  congr 1
  · refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2.2.2
      have h2 := (Finset.mem_filter.mp hp₂).2.2.2
      ext; · exact heq
      · linear_combination h1 - h2 - heq
    · intro x hx; rw [Finset.mem_filter] at hx
      exact ⟨(x, -x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2, neg_ne_zero.mpr hx.2, add_neg_cancel x⟩, rfl⟩
    · intro p hp
      have hadd : p.1 + p.2 = 0 := (Finset.mem_filter.mp hp).2.2.2
      have hp2 : p.2 = (-1) * p.1 := by linear_combination hadd
      rw [hadd, psi_zero, mul_one, hp2, chi_mul, chi_add_lab]; ring
  · simp_rw [Finset.sum_mul]; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => (p.1 + p.2, p.1 / (p.1 + p.2))) ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_filter] at hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, hp.2.2.2⟩, Finset.mem_univ _, div_ne_zero hp.2.1 hp.2.2.2, ?_⟩
      intro hdiv; rw [field_div_eq_one_iff_eq hp.2.2.2] at hdiv
      exact hp.2.2.1 (by linear_combination -hdiv)
    · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_filter] at hp₁ hp₂
      have hs : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Prod.fst heq
      have hd : p₁.1 / (p₁.1 + p₁.2) = p₂.1 / (p₂.1 + p₂.2) := congrArg Prod.snd heq
      rw [hs, div_left_inj' hp₂.2.2.2] at hd
      ext; · exact hd
      · linear_combination hs - hd
    · intro q hq; rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hq
      refine ⟨(q.1 * q.2, q.1 * (1 - q.2)), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mul_ne_zero hq.1.2 hq.2.2.1, mul_ne_zero hq.1.2 (sub_ne_zero.mpr hq.2.2.2.symm),
        by rw [show q.1 * q.2 + q.1 * (1 - q.2) = q.1 by ring]; exact hq.1.2⟩, ?_⟩
      ext; · ring
      · have hsum : q.1 * q.2 + q.1 * (1 - q.2) = q.1 := by ring
        rw [hsum, mul_div_cancel_left₀ _ hq.1.2]
    · intro p hp; rw [Finset.mem_filter] at hp
      have hz : p.1 + p.2 ≠ 0 := hp.2.2.2
      have hp1 : p.1 = (p.1 + p.2) * (p.1 / (p.1 + p.2)) := (mul_div_cancel₀ _ hz).symm
      have hp2 : p.2 = (p.1 + p.2) * (1 - p.1 / (p.1 + p.2)) := by rw [mul_sub, mul_one, ← hp1]; ring
      calc D.chi α p.1 * D.chi β p.2 * D.psi (p.1 + p.2)
          = D.chi α ((p.1 + p.2) * (p.1 / (p.1 + p.2))) *
              D.chi β ((p.1 + p.2) * (1 - p.1 / (p.1 + p.2))) * D.psi (p.1 + p.2) := by
                conv_lhs => arg 1; arg 1; rw [hp1]
                conv_lhs => arg 1; arg 2; rw [hp2]
        _ = D.chi α (p.1 / (p.1 + p.2)) * D.chi β (1 - p.1 / (p.1 + p.2)) *
              (D.chi (α + β) (p.1 + p.2) * D.psi (p.1 + p.2)) := by
                rw [chi_mul, chi_mul, chi_add_lab]; ring

private lemma gauss_mul_gauss_neg (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    D.gauss α * D.gauss (-α) = if α = 0 then 1 else D.chi α (-1) * (D.q : ℂ) := by
  split_ifs with hα
  · subst hα; rw [neg_zero, gauss_zero]; ring
  · rw [gauss_mul_gauss_split, add_neg_cancel, sum_chi_fq_units D hq 0, if_pos rfl,
      jacobi_neg D hq α, if_neg hα, gauss_zero]
    have hneg : D.chi (-α) (-1) = D.chi α (-1) := by rw [chi_neg_lab, star_chi_neg_one]
    rw [hneg]; ring

private lemma star_gauss (D : FieldData) (α : D.Lab) :
    star (D.gauss α) = D.chi α (-1) * D.gauss (-α) := by
  simp only [FieldData.gauss, FieldData.gaussG, one_mul, star_sum, star_mul']
  have hbij : ∑ x ∈ Finset.univ.filter (fun x : D.Fq => x ≠ 0),
        star (D.psi x) * star (D.chi α x) =
      ∑ y ∈ Finset.univ.filter (fun y : D.Fq => y ≠ 0),
        D.chi α (-1) * (D.chi (-α) y * D.psi y) := by
    refine Finset.sum_bij (fun x _ => -x) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ _, neg_ne_zero.mpr hx.2⟩
    · intro x₁ _ x₂ _ h; exact neg_inj.mp h
    · intro y hy; rw [Finset.mem_filter] at hy
      exact ⟨-y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr hy.2⟩, neg_neg y⟩
    · intro x _
      rw [← psi_neg, ← chi_neg_lab]
      have hmx : -x = (-1 : D.Fq) * x := by ring
      rw [hmx, chi_mul, chi_neg_lab D α (-1), star_chi_neg_one]
      have hsq : D.chi α (-1) * D.chi α (-1) = 1 := by rw [← sq, chi_neg_one_sq]
      calc D.psi ((-1 : D.Fq) * x) * D.chi (-α) x
          = (D.chi α (-1) * D.chi α (-1)) * (D.psi ((-1 : D.Fq) * x) * D.chi (-α) x) := by
              rw [hsq, one_mul]
        _ = D.chi α (-1) * (D.chi α (-1) * D.chi (-α) x * D.psi ((-1 : D.Fq) * x)) := by ring
  have hcomm : (∑ x ∈ Finset.univ.filter (fun x : D.Fq => x ≠ 0),
      star (D.psi x) * star (D.chi α x)) =
      ∑ x ∈ Finset.univ.filter (fun x : D.Fq => x ≠ 0), star (D.chi α x) * star (D.psi x) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← hcomm, hbij, ← Finset.mul_sum]

lemma Dgate_iso (D : FieldData) (hq : 2 < D.q) (γ : D.Lab) :
    (Dgate D γ).conjTranspose * Dgate D γ = 1 := by
  ext c₁ c₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.conjTranspose_apply, Dgate, Matrix.diagonal_apply]
  by_cases h12 : c₁ = c₂
  · subst h12
    rw [if_pos rfl, Finset.sum_eq_single c₁]
    · simp only [↓reduceIte]
      cases c₁ with
      | none => simp
      | some α =>
          dsimp only
          by_cases hne : α ≠ γ - α
          · rw [if_pos hne]
            have hba : (γ - α) - α ≠ 0 := fun h => hne (by linear_combination -h)
            have hq_pos : (0 : ℝ) < D.q := by exact_mod_cast q_pos D
            have hqc : (D.q : ℂ) ≠ 0 := by exact_mod_cast (q_pos D).ne'
            have hsq_sq : (Real.sqrt D.q : ℂ) * (Real.sqrt D.q : ℂ) = (D.q : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq_pos.le, Complex.ofReal_natCast]
            have hg_sq : star (D.gauss ((γ - α) - α)) * D.gauss ((γ - α) - α) = (D.q : ℂ) := by
              rw [star_gauss, mul_assoc, mul_comm (D.gauss (-((γ - α) - α))),
                gauss_mul_gauss_neg D hq ((γ - α) - α), if_neg hba]
              have hsq1 : D.chi ((γ - α) - α) (-1) * (D.chi ((γ - α) - α) (-1) * (D.q : ℂ)) =
                  D.chi ((γ - α) - α) (-1) ^ 2 * (D.q : ℂ) := by ring
              rw [hsq1, chi_neg_one_sq, one_mul]
            have hchi_sq : star (D.chi (γ - α) (-1)) * D.chi (γ - α) (-1) = 1 := by
              rw [star_chi_neg_one, ← sq, chi_neg_one_sq]
            simp only [zeta]
            rw [star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
            calc (star (D.chi (γ - α) (-1)) * star (D.gauss ((γ - α) - α))) / (Real.sqrt D.q : ℂ) *
                  (D.chi (γ - α) (-1) * D.gauss ((γ - α) - α) / (Real.sqrt D.q : ℂ))
                = (star (D.chi (γ - α) (-1)) * D.chi (γ - α) (-1)) *
                    (star (D.gauss ((γ - α) - α)) * D.gauss ((γ - α) - α)) /
                    ((Real.sqrt D.q : ℂ) * (Real.sqrt D.q : ℂ)) := by ring
              _ = 1 * (D.q : ℂ) / (D.q : ℂ) := by rw [hchi_sq, hg_sq, hsq_sq]
              _ = 1 := by rw [one_mul, div_self hqc]
          · rw [if_neg hne]; simp
    · intro c _ hc
      by_cases hcc : c = c₁
      · exact absurd hcc hc
      · simp [hcc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [if_neg h12]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : c = c₁
    · subst h1; simp [h12]
    · simp [h1]
end MixedGauss


noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity Polynomial
open scoped ComplexConjugate Matrix
namespace MixedBlockCounterexample

private def input (D : FieldData) : InRegNonHard D :=
  ⟨⟨(.inr 1,.inl (1,0),true,.inl (1,0)),by
      change ∃ ab : D.Lab × D.Lab, Sum.inl (1,0) = (Sum.inl ab : D.BIrr) ∧ ab.1+ab.2=1 ∧ ab=(1,0)
      exact ⟨(1,0),rfl,add_zero _,rfl⟩⟩,rfl⟩

private lemma prepared_col (D : FieldData) (x : InRegNonHard D) (m : NonHardMid D) :
    (nonHardLocal D * nonHardPrepare D) m x =
      if m.1=x then nonHardU2 D x m.2 false else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x,false)]
  · by_cases h : m.1=x <;> simp [nonHardLocal,nonHardPrepare,subMat,permMat,h]
  · intro b _ hb
    simp [nonHardPrepare,permMat,hb]
  · simp

private lemma expected (D : FieldData) (hq : D.q=3) :
    (totalA D).submatrix Subtype.val Subtype.val (nonHardOut D (input D) false) (input D) =
      zeta D 1 0 := by
  have : Fact (1<D.q-1) := ⟨by omega⟩
  have h10 : (1:D.Lab) ≠ 0 := one_ne_zero
  have hlt : (0:D.Lab).val < (1:D.Lab).val := by simp [ZMod.val_one]
  have hh := A70_case4c D (by omega) 1 0 hlt
  simpa [totalA,input,nonHardOut,nonHardOutCore,nonHardOutIrr,h10,hlt] using hh

private lemma actual (D : FieldData) (hq : D.q=3) :
    (nonHardFinish D * (nonHardLocal D * nonHardPrepare D)) (nonHardOut D (input D) false) (input D) =
      zeta D 0 1 := by
  let x := input D
  have : Fact (1<D.q-1) := ⟨by omega⟩
  have h10 : (1:D.Lab) ≠ 0 := one_ne_zero
  have hlt : (0:D.Lab).val < (1:D.Lab).val := by simp [ZMod.val_one]
  change (nonHardFinish D * (nonHardLocal D * nonHardPrepare D)) (nonHardOut D x false) x = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp [prepared_col,nonHardFinish,permMat,Fintype.sum_bool,nonHardU2,nonHardU2OfColumn,
      x,input,nonHardMixedPhase,h10,hlt]
  · intro b _ hb
    simp [prepared_col,hb]
  · simp

private lemma phase_ne (D : FieldData) (hq : D.q=3) (hp : D.p=3) : zeta D 1 0 ≠ zeta D 0 1 := by
  have : Fact (1<D.q-1) := ⟨by omega⟩
  have h10 : (1:D.Lab) ≠ 0 := one_ne_zero
  have hpar0 : D.chi 0 (-1) = 1 := by rw [chi_neg_one_eq D (by omega)]; simp
  have hpar1 : D.chi 1 (-1) = -1 := by rw [chi_neg_one_eq D (by omega)]; simp [hp,ZMod.val_one]
  have hneg : -(1:D.Lab) = 1 := by
    change -(1 : ZMod (D.q-1)) = 1
    rw [hq]
    decide
  have hu := MixedGauss.Dgate_iso D (by omega) 1
  have hdiag := congrFun (congrFun hu (some (1:D.Lab))) (some (1:D.Lab))
  have hnz : zeta D 1 0 ≠ 0 := by
    intro hz
    simp [Dgate,Matrix.mul_diagonal,Matrix.conjTranspose_apply,h10,hz] at hdiag
  have hminus : zeta D 0 1 = - zeta D 1 0 := by
    simp [zeta,hpar1,hpar0,hneg,neg_div]
  intro he
  apply hnz
  linear_combination (he.trans hminus)/2

end MixedBlockCounterexample

open MixedBlockCounterexample

theorem solution : ¬ (∀ (D : FieldData) (hq : 2 < D.q),
    (totalA D).submatrix Subtype.val Subtype.val =
      nonHardFinish D * (nonHardLocal D * nonHardPrepare D) ∧
    (nonHardPrepare D).conjTranspose * nonHardPrepare D = 1 ∧
    (nonHardLocal D).conjTranspose * nonHardLocal D = 1) := by
  intro h
  obtain ⟨D,hq,hp⟩ := fieldData_three
  let x := input D
  have hm := congrFun (congrFun (h D (by omega)).1 (nonHardOut D x false)) x
  exact phase_ne D hq hp ((expected D hq).symm.trans (hm.trans (actual D hq)))
