-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.Raw.factor_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:33:43.530982+00:00
-- url     : https://prove2.me/submissions/7befcebf-66e7-45c0-a6bb-8fb99a706bcf

import Definitions.hex_09.hex_ea.Def_STOC2027BoolCSP_Approximation_ScoreFactor
import Definitions.hex_e2.hex_4f.Def_STOC2027BoolCSP_Approximation_RawDataU
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open Encoding (encRat)

namespace FPT

/-! ### Raw computations -/

def getE (M : RawMat) (i j : ℕ) : ℚ := (M.getD i []).getD j 0

def clogR (r : ℚ) : ℕ := (List.range r.num.natAbs.size).countP (fun k => decide ((2:ℚ)^k < r))
def precR (N : ℕ) (μ : ℚ) : ℕ := clogR (16 * N / μ) + 1
def degR (N : ℕ) (μ : ℚ) : ℕ := 3 * N * clogR (12 * N ^ 2 / μ)

def atanR (a n : ℕ) : ℚ :=
  ((List.range n).map fun i => (if i % 2 = 0 then (1:ℚ) else -1) /
    (((a ^ (2 * i + 1) : ℕ) : ℚ) * ((2 * i + 1 : ℕ) : ℚ))).sum
def machR (n : ℕ) : ℚ := 16 * atanR 5 n - 4 * atanR 239 n

def sqrtStep (n t m : ℕ) : ℕ := if (2 * t + 1) ^ 2 ≤ n / 2 ^ (2 * m) then 2 * t + 1 else 2 * t
def sqrtR (n M : ℕ) : ℕ := (List.range M).reverse.foldl (fun t m => sqrtStep n t m) 0

def idE (i j : ℕ) : ℚ := if i = j then 1 else 0

def mk (N : ℕ) (g : ℕ → ℕ → ℚ) : RawMat :=
  (List.range N).map fun i => (List.range N).map fun j => g i j

def xMat (N : ℕ) (δ : ℚ) (M : RawMat) : RawMat :=
  mk N fun i j => idE i j - (1 / (N : ℚ)) * (δ * getE M i j + (1 - δ) * idE i j)

def lmul (N : ℕ) (P X : RawMat) : RawMat :=
  mk N fun i k => ((List.range N).map fun j => getE P i j * getE X j k).sum

abbrev State := ℕ × ℚ × RawMat × RawMat
def encState : State ↪ List Bool := encPair encUnary (encPair encRat (encPair encRawMat encRawMat))

def stepF (par : ℕ × RawMat) (s : State) : State :=
  let c' := s.2.1 * (((2 * s.1 : ℕ) : ℚ) - 1) / (((2 * s.1 + 2 : ℕ) : ℚ))
  let P' := lmul par.1 s.2.2.1 par.2
  (s.1 + 1, c', P', mk par.1 fun i j => getE s.2.2.2 i j + c' * getE P' i j)

/-- loop parameters: dimension and the matrix `X`. -/
def parF (k : ℕ) (x : RawMat × ℚ) : ℕ × RawMat :=
  (x.1.length, xMat x.1.length (machR (precR x.1.length x.2) / ((k : ℚ) + 1)) x.1)
def cntF (x : RawMat × ℚ) : ℕ := degR x.1.length x.2
def initF (x : RawMat × ℚ) : State :=
  (0, -1, mk x.1.length idE, mk x.1.length fun _ _ => 0)
def sclF (x : RawMat × ℚ) : ℚ :=
  (sqrtR (x.1.length * 4 ^ precR x.1.length x.2) (precR x.1.length x.2 + x.1.length) : ℚ) /
      2 ^ precR x.1.length x.2
def postF (x : RawMat × ℚ) (st : State) : RawMat :=
  mk x.1.length fun i j => sclF x * (idE i j - getE st.2.2.2 i j)

def rawF (k : ℕ) (x : RawMat × ℚ) : RawMat :=
  postF x ((stepF (parF k x))^[cntF x] (initF x))

/-! ### Scalar refinements -/

theorem countP_range_lt (n c : ℕ) :
    (List.range n).countP (fun k => decide (k < c)) = min n c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : n < c
    · simp [h]; omega
    · simp [h]; omega

theorem two_pow_lt_iff (r : ℚ) (k : ℕ) : (2:ℚ) ^ k < r ↔ k < ceilLog2 r := by
  unfold ceilLog2
  rcases le_or_gt r 0 with hr | hr
  · rw [Int.clog_of_right_le_zero _ hr]
    simp only [Int.toNat_zero, Nat.not_lt_zero, iff_false, not_lt]
    exact hr.trans (by positivity)
  · have h := Int.zpow_lt_iff_lt_clog (b := 2) (by norm_num) (x := (k : ℤ)) hr
    simp only [Nat.cast_ofNat, zpow_natCast] at h
    rw [h]
    omega

theorem clogR_eq (r : ℚ) : clogR r = ceilLog2 r := by
  unfold clogR
  have hc : ceilLog2 r ≤ r.num.natAbs.size := by
    by_contra hlt
    push Not at hlt
    have h1 := (two_pow_lt_iff r _).2 hlt
    have h2 : r ≤ (r.num.natAbs : ℚ) := by
      rcases le_or_gt r 0 with hr | hr
      · exact hr.trans (by positivity)
      · have hn : 0 < r.num := Rat.num_pos.2 hr
        have : (r.num.natAbs : ℚ) = r.num := by
          rw [Nat.cast_natAbs]; push_cast; rw [abs_of_pos (by exact_mod_cast hn)]
        rw [this]
        have hd : (1:ℚ) ≤ r.den := by exact_mod_cast r.den_pos
        have hn' : (0:ℚ) ≤ r.num := by exact_mod_cast hn.le
        calc r = (r.num : ℚ) / r.den := (Rat.num_div_den r).symm
          _ ≤ r.num := div_le_self hn' hd
    have h3 : (r.num.natAbs : ℚ) < 2 ^ r.num.natAbs.size := by
      exact_mod_cast Nat.lt_size_self _
    linarith
  have : (List.range r.num.natAbs.size).countP (fun k => decide ((2:ℚ)^k < r)) =
      (List.range r.num.natAbs.size).countP (fun k => decide (k < ceilLog2 r)) := by
    congr 1; funext k; simp [two_pow_lt_iff]
  rw [this, countP_range_lt]; omega

theorem precR_eq (N : ℕ) (μ : ℚ) : precR N μ = sfPrec N μ := by
  simp [precR, sfPrec, clogR_eq]

theorem degR_eq (N : ℕ) (μ : ℚ) : degR N μ = sfDegree N μ := by
  simp [degR, sfDegree, clogR_eq]

theorem lsum_range (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem atanR_eq (a n : ℕ) : atanR a n = arctanPartial (1 / a) n := by
  unfold atanR arctanPartial
  rw [lsum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd i with h | h
  · have : i % 2 = 0 := Nat.even_iff.1 h
    rw [if_pos this, h.neg_one_pow, one_div_pow]
    push_cast
    rw [← div_div]; ring
  · have : i % 2 = 1 := Nat.odd_iff.1 h
    rw [if_neg (by omega), h.neg_one_pow, one_div_pow]
    push_cast
    rw [← div_div]; ring

theorem machR_eq (n : ℕ) : machR n = machinPi n := by
  simp [machR, machinPi, atanR_eq]

theorem sqrt_rec (n : ℕ) : Nat.sqrt n =
    if (2 * Nat.sqrt (n / 4) + 1) ^ 2 ≤ n then 2 * Nat.sqrt (n / 4) + 1 else 2 * Nat.sqrt (n / 4) := by
  set r := Nat.sqrt (n / 4)
  have h1 : r * r ≤ n / 4 := Nat.sqrt_le _
  have h2 : n / 4 < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
  have h1' : 4 * (r * r) ≤ n := by omega
  have h2' : n < 4 * ((r + 1) * (r + 1)) := by omega
  split_ifs with h
  · symm; rw [Nat.eq_sqrt]; constructor
    · nlinarith
    · nlinarith
  · symm; rw [Nat.eq_sqrt]; constructor
    · nlinarith
    · push Not at h; nlinarith

theorem sqrtStep_eq (n m : ℕ) : sqrtStep n (Nat.sqrt (n / 4 ^ (m + 1))) m = Nat.sqrt (n / 4 ^ m) := by
  have e1 : n / 4 ^ (m + 1) = n / 4 ^ m / 4 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have e2 : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  rw [sqrt_rec (n / 4 ^ m), sqrtStep, e1, e2]

theorem sqrtR_fold (n : ℕ) : ∀ M, (List.range M).reverse.foldl (fun t m => sqrtStep n t m)
    (Nat.sqrt (n / 4 ^ M)) = Nat.sqrt n := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, sqrtStep_eq, ih]

theorem sqrtR_eq (N K : ℕ) : sqrtR (N * 4 ^ K) (K + N) = Nat.sqrt (N * 4 ^ K) := by
  unfold sqrtR
  have : (N * 4 ^ K) / 4 ^ (K + N) = 0 := by
    apply Nat.div_eq_of_lt
    rw [pow_add, mul_comm]
    apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    calc N < 2 ^ N := Nat.lt_two_pow_self
      _ ≤ 4 ^ N := Nat.pow_le_pow_left (by norm_num) N
  have h := sqrtR_fold (N * 4 ^ K) (K + N)
  rw [this, Nat.sqrt_zero] at h
  exact h

end FPT



namespace FPT

variable {N : ℕ}

theorem getE_rawMat (A : Matrix (Fin N) (Fin N) ℚ) (i j : Fin N) :
    getE (rawMat A) i j = A i j := by
  simp [getE, rawMat]

theorem mk_eq_rawMat (g : ℕ → ℕ → ℚ) (A : Matrix (Fin N) (Fin N) ℚ)
    (h : ∀ i j : Fin N, g i j = A i j) : mk N g = rawMat A := by
  apply List.ext_getElem
  · simp [mk, rawMat]
  · intro i h1 h2
    apply List.ext_getElem
    · simp [mk, rawMat]
    · intro j h3 h4
      simp only [mk, rawMat, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      simp only [mk, List.length_map, List.length_range] at h1
      simp only [mk, List.getElem_map, List.getElem_range, List.length_map, List.length_range] at h3
      exact h ⟨i, h1⟩ ⟨j, h3⟩

theorem lmul_eq (P X : Matrix (Fin N) (Fin N) ℚ) :
    lmul N (rawMat P) (rawMat X) = rawMat (P * X) := by
  unfold lmul
  apply mk_eq_rawMat
  intro i k
  rw [lsum_range, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
  simp [getE_rawMat]

theorem xMat_eq (δ : ℚ) (M : RawMat) (B : Matrix (Fin N) (Fin N) ℚ)
    (hB : ∀ i j : Fin N, getE M i j = B i j) :
    xMat N δ M = rawMat (1 - (1 / (N : ℚ)) • (δ • B + (1 - δ) • (1 : Matrix (Fin N) (Fin N) ℚ))) := by
  unfold xMat
  apply mk_eq_rawMat
  intro i j
  simp [idE, Matrix.one_apply, Fin.ext_iff, hB]
  split_ifs <;> ring

theorem sqrtCoeff_succ (i : ℕ) :
    sqrtCoeff (i + 1) = sqrtCoeff i * (((2 * i : ℕ) : ℚ) - 1) / ((2 * i + 2 : ℕ) : ℚ) := by
  unfold sqrtCoeff
  have h := Nat.succ_mul_centralBinom_succ i
  simp only [Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((2 * (i + 1)).choose (i + 1) : ℚ) = 2 * (2 * i + 1) * ((2 * i).choose i) / (i + 1) := by
    rw [eq_div_iff (by positivity)]
    have : ((i + 1) * (2 * (i + 1)).choose (i + 1) : ℚ) = (2 * (2 * i + 1) * (2 * i).choose i : ℕ) := by
      exact_mod_cast h
    push_cast at this
    linarith
  have hne : (2 * (i : ℚ) - 1) ≠ 0 := by
    intro h0
    have : (2 * i : ℚ) = 1 := by linarith
    have : (2 * i : ℕ) = 1 := by exact_mod_cast this
    omega
  have h1 : (2 * (i : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((i : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  rw [h', show (2 * ((i : ℚ) + 1) - 1) = 2 * i + 1 by ring]
  field_simp
  ring

/-- partial sums of the binomial series. -/
def Sm (X : Matrix (Fin N) (Fin N) ℚ) (i : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  ∑ j ∈ Finset.Icc 1 i, sqrtCoeff j • X ^ j

theorem stepF_inv (X : Matrix (Fin N) (Fin N) ℚ) (i : ℕ) :
    stepF (N, rawMat X) (i, sqrtCoeff i, rawMat (X ^ i), rawMat (Sm X i)) =
      (i + 1, sqrtCoeff (i + 1), rawMat (X ^ (i + 1)), rawMat (Sm X (i + 1))) := by
  simp only [stepF, lmul_eq, ← pow_succ, ← sqrtCoeff_succ]
  congr 3
  apply mk_eq_rawMat
  intro a b
  rw [getE_rawMat, getE_rawMat]
  simp [Sm, Finset.sum_Icc_succ_top (show 1 ≤ i + 1 by omega), Matrix.add_apply]

theorem iter_eq (X : Matrix (Fin N) (Fin N) ℚ) (n : ℕ) :
    (stepF (N, rawMat X))^[n]
      (0, -1, rawMat (1 : Matrix (Fin N) (Fin N) ℚ), rawMat (0 : Matrix (Fin N) (Fin N) ℚ)) =
      (n, sqrtCoeff n, rawMat (X ^ n), rawMat (Sm X n)) := by
  induction n with
  | zero => simp [sqrtCoeff, Sm]
  | succ n ih => rw [Function.iterate_succ_apply', ih, stepF_inv]

theorem rawF_eq (k : ℕ) (M : RawMat) (μ : ℚ) (B : Matrix (Fin N) (Fin N) ℚ)
    (hN : M.length = N) (hB : ∀ i j : Fin N, getE M i j = B i j) :
    rawF k (M, μ) = rawMat (scoreFactor k N B μ) := by
  subst hN
  have hinit : initF (M, μ) = (0, -1, rawMat (1 : Matrix (Fin M.length) (Fin M.length) ℚ),
      rawMat (0 : Matrix (Fin M.length) (Fin M.length) ℚ)) := by
    simp only [initF]
    congr 3
    · exact mk_eq_rawMat _ _ fun i j => by simp [idE, Matrix.one_apply, Fin.ext_iff]
    · exact mk_eq_rawMat _ _ fun i j => by simp
  unfold rawF parF cntF postF sclF
  rw [hinit]
  simp only
  rw [precR_eq, degR_eq, machR_eq, xMat_eq _ _ B hB, iter_eq]
  apply mk_eq_rawMat
  intro i j
  rw [sqrtR_eq, getE_rawMat]
  simp [scoreFactor, sfX, Sm, idE, Matrix.one_apply, Fin.ext_iff]

end FPT



namespace FPT

abbrev encIn : RawMat × ℚ ↪ List Bool := encPair encRawMat encRat

theorem sqrtStep_growth (n t m : ℕ) : (encNat (sqrtStep n t m)).length ≤ (encNat t).length + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  unfold sqrtStep
  split_ifs
  · rw [Nat.size_le]
    have := Nat.lt_size_self t
    rw [pow_succ]; omega
  · rw [Nat.size_le]
    have := Nat.lt_size_self t
    rw [pow_succ]; omega

abbrev eS := encPair (encPair (encPair encNat encUnary) encNat) encUnary

theorem sqrtStep_pt :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => sqrtStep p.1.1.1 p.1.2 p.2) eS encNat := by
  have h1 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 * p.1.2 + 1) eS encNat := by
    fun_prop
  have h0 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 * p.1.2) eS encNat := by
    fun_prop
  have h2 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (2 * p.1.2 + 1) ^ 2) eS encNat :=
    ComputableTidilyInPolyTime.binary_pow' h1 (ComputableTidilyInPolyTime.const 2)
  have h3 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 * p.2) eS encUnary := by
    fun_prop
  have h4 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) eS encNat := by
    fun_prop
  have h5 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1 / 2 ^ (2 * p.2)) eS
      encNat :=
    ComputableTidilyInPolyTime.binary_div' h4 (ComputableTidilyInPolyTime.binary_two_pow.comp h3)
  exact .of_tidy (ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_le' h2 h5) h1 h0)

theorem sqrtR_pt : ComputableInPolyTime (fun p : ℕ × ℕ => sqrtR p.1 p.2) (encPair encNat encUnary) encNat := by
  have hl : ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.2).reverse) (encPair encNat encUnary)
      (encList encUnary) := by
    fun_prop
  unfold sqrtR
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary) (par := id)
    (step := fun (p : ℕ × ℕ) t m => sqrtStep p.1 t m) id' hl (const 0) sqrtStep_pt
    (growth := fun _ => 1) (.const 1) (fun x state value _ => sqrtStep_growth _ _ _)

@[fun_prop] theorem sqrtR_pt' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => sqrtR (f a) (g a)) input encNat :=
  sqrtR_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem clogR_pt : ComputableInPolyTime clogR encRat encUnary := by unfold clogR; fun_prop
@[fun_prop] theorem clogR_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) : ComputableInPolyTime (fun a => clogR (f a)) input encUnary :=
  clogR_pt.comp hf

theorem machR_pt : ComputableInPolyTime machR encUnary encRat := by unfold machR atanR; fun_prop
@[fun_prop] theorem machR_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) : ComputableInPolyTime (fun a => machR (f a)) input encRat :=
  machR_pt.comp hf

theorem precR_pt : ComputableInPolyTime (fun x : RawMat × ℚ => precR x.1.length x.2) encIn encUnary := by
  unfold precR encIn encRawMat; fun_prop

theorem cntF_pt : ComputableInPolyTime cntF encIn encUnary := by
  unfold cntF degR encIn encRawMat; fun_prop

theorem xMat_pt : ComputableInPolyTime (fun p : (ℕ × ℚ) × RawMat => xMat p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encRat) encRawMat) encRawMat := by
  unfold xMat mk getE idE encRawMat
  fun_prop

theorem parF_pt (k : ℕ) : ComputableInPolyTime (parF k) encIn (encPair encUnary encRawMat) := by
  have h1 : ComputableInPolyTime (fun x : RawMat × ℚ => x.1.length) encIn encUnary := by
    unfold encIn encRawMat; fun_prop
  have h2 : ComputableInPolyTime (fun x : RawMat × ℚ =>
      machR (precR x.1.length x.2) / ((k : ℚ) + 1)) encIn encRat := by
    have := precR_pt; fun_prop
  have h3 : ComputableInPolyTime (fun x : RawMat × ℚ => x.1) encIn encRawMat := fst _ _
  exact h1.prod (xMat_pt.comp ((h1.prod h2).prod h3))

theorem initF_pt : ComputableInPolyTime initF encIn encState := by
  unfold initF encState mk idE encIn encRawMat; fun_prop

theorem stepF_pt : ComputableInPolyTime (fun p : (ℕ × RawMat) × State => stepF p.1 p.2)
    (encPair (encPair encUnary encRawMat) encState) encState := by
  unfold stepF lmul mk getE encState encRawMat
  fun_prop

theorem sclF_pt : ComputableInPolyTime sclF encIn encRat := by
  have := precR_pt
  have h1 : ComputableInPolyTime (fun x : RawMat × ℚ => x.1.length) encIn encUnary := by
    unfold encIn encRawMat; fun_prop
  unfold sclF
  fun_prop

@[fun_prop] theorem sclF_pt' {α : Type} {input : α ↪ List Bool} {f : α → RawMat × ℚ}
    (hf : ComputableInPolyTime f input encIn) : ComputableInPolyTime (fun a => sclF (f a)) input encRat :=
  sclF_pt.comp hf

theorem postF_pt : ComputableInPolyTime (fun p : (RawMat × ℚ) × State => postF p.1 p.2)
    (encPair encIn encState) encRawMat := by
  unfold postF mk getE idE encState encIn encRawMat
  beta_reduce
  fun_prop

end FPT



namespace FPT

theorem encRat_length (q : ℚ) : (encRat q).length = 2 * q.num.natAbs.size + q.den.size + 3 := by
  have h : ∀ n, (Encoding.encNat n).length = n.size := fun n => Nat.size_eq_bits_len n
  have h2 : ∀ z : ℤ, (Encoding.encInt z).length = z.natAbs.size + 1 := fun z => by
    show (decide (z < 0) :: Encoding.encNat z.natAbs).length = _
    simp [h]
  simp [Encoding.encRat, Encoding.encPair, Encoding.frame, h, h2]
  ring

theorem encRat_len_le (q : ℚ) (T Z : ℕ) (hT : 0 < T) (hz : ∃ z : ℤ, q * T = z)
    (hZ : |q| * T ≤ Z) : (encRat q).length ≤ 2 * Z.size + T.size + 3 := by
  obtain ⟨z, hz⟩ := hz
  have hTq : (T : ℚ) ≠ 0 := by positivity
  have hq : q = Rat.divInt z T := by
    rw [Rat.divInt_eq_div]; push_cast; rw [← hz]; field_simp
  have hden : q.den ≤ T := by
    have := Rat.den_dvd z T
    rw [← hq] at this
    exact Nat.le_of_dvd hT (by exact_mod_cast this)
  have hnum : q.num.natAbs ≤ Z := by
    have hzZ : (z.natAbs : ℚ) ≤ Z := by
      rw [Nat.cast_natAbs]; push_cast; rw [← hz, abs_mul]
      simpa using hZ
    rcases eq_or_ne z 0 with h0 | h0
    · have : q = 0 := by rw [hq, h0]; simp
      simp [this]
    · have hd := Rat.num_dvd z (by exact_mod_cast hT.ne' : (T : ℤ) ≠ 0)
      rw [← hq] at hd
      have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 h0) (Int.natAbs_dvd_natAbs.2 hd)
      have : (q.num.natAbs : ℚ) ≤ Z := (by exact_mod_cast h1 : (q.num.natAbs : ℚ) ≤ z.natAbs).trans hzZ
      exact_mod_cast this
  rw [encRat_length]
  have := Nat.size_le_size hnum
  have := Nat.size_le_size hden
  omega

theorem size_pow_le (n i : ℕ) : (n ^ i).size ≤ i * n.size + 1 := by
  rw [Nat.size_le]
  calc n ^ i ≤ (2 ^ n.size) ^ i := Nat.pow_le_pow_left (Nat.lt_size_self n).le i
    _ = 2 ^ (i * n.size) := by rw [← pow_mul, mul_comm]
    _ < 2 ^ (i * n.size + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- integers inside `ℚ`. -/
abbrev Zs : Subring ℚ := (Int.castRingHom ℚ).range

theorem mem_Zs {q : ℚ} : q ∈ Zs ↔ ∃ z : ℤ, q = z := by
  simp [Zs, RingHom.mem_range, eq_comm]

theorem natCast_mem_Zs (n : ℕ) : (n : ℚ) ∈ Zs := mem_Zs.2 ⟨n, by simp⟩

variable {N : ℕ}

theorem sum_entry_len_le (A : Matrix (Fin N) (Fin N) ℚ) :
    ∑ a, ∑ b, (encRat (A a b)).length ≤ (encRawMat (rawMat A)).length := by
  unfold encRawMat rawMat
  rw [length_encList]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
  apply Finset.sum_le_sum
  intro a _
  rw [length_encList]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
  have : ∑ b, (encRat (A a b)).length ≤ ∑ b, (2 * (encRat (A a b)).length + 1) :=
    Finset.sum_le_sum (fun b _ => by omega)
  omega

theorem entry_len_le (A : Matrix (Fin N) (Fin N) ℚ) (a b : Fin N) :
    (encRat (A a b)).length ≤ (encRawMat (rawMat A)).length := by
  refine le_trans ?_ (sum_entry_len_le A)
  refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (encRat (A a b)).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  exact Finset.single_le_sum (f := fun b => (encRat (A a b)).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ b)

theorem encRawMat_len_le (A : Matrix (Fin N) (Fin N) ℚ) (E : ℕ)
    (h : ∀ a b, (encRat (A a b)).length ≤ E) :
    (encRawMat (rawMat A)).length ≤ N * (2 * (N * (2 * E + 1)) + 1) := by
  unfold encRawMat rawMat
  rw [length_encList]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
  calc _ ≤ ∑ _a : Fin N, (2 * (N * (2 * E + 1)) + 1) := by
        apply Finset.sum_le_sum
        intro a _
        rw [length_encList]
        simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
        have : ∑ b, (2 * (encRat (A a b)).length + 1) ≤ ∑ _b : Fin N, (2 * E + 1) :=
          Finset.sum_le_sum (fun b _ => by have := h a b; omega)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
        omega
    _ = _ := by simp

/-! ### Common denominator and magnitude of the entries of `X` -/

def Dn (X : Matrix (Fin N) (Fin N) ℚ) : ℕ := ∏ a, ∏ b, (X a b).den

theorem Dn_pos (X : Matrix (Fin N) (Fin N) ℚ) : 0 < Dn X :=
  Finset.prod_pos fun a _ => Finset.prod_pos fun b _ => (X a b).den_pos

theorem Dn_le (X : Matrix (Fin N) (Fin N) ℚ) : Dn X ≤ 2 ^ (encRawMat (rawMat X)).length := by
  unfold Dn
  calc ∏ a, ∏ b, (X a b).den ≤ ∏ a, ∏ b, 2 ^ (encRat (X a b)).length := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro a _
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro b _
        have h1 := Nat.lt_size_self (X a b).den
        have h2 : (X a b).den.size ≤ (encRat (X a b)).length := by rw [encRat_length]; omega
        exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2)
    _ = 2 ^ ∑ a, ∑ b, (encRat (X a b)).length := by
        rw [← Finset.prod_pow_eq_pow_sum]
        congr 1; funext a
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (sum_entry_len_le X)

theorem X_int (X : Matrix (Fin N) (Fin N) ℚ) (a b : Fin N) : X a b * Dn X ∈ Zs := by
  have hd : (X a b).den ∣ Dn X :=
    (Finset.dvd_prod_of_mem (fun b => (X a b).den) (Finset.mem_univ b)).trans
      (Finset.dvd_prod_of_mem (fun a => ∏ b, (X a b).den) (Finset.mem_univ a))
  obtain ⟨c, hc⟩ := hd
  rw [hc]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]
  exact Subring.mul_mem _ (mem_Zs.2 ⟨_, rfl⟩) (natCast_mem_Zs c)

theorem abs_le_num (q : ℚ) : |q| ≤ (q.num.natAbs : ℚ) := by
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [Nat.cast_natAbs]
  push_cast
  calc |q| = |(q.num : ℚ) / q.den| := by rw [Rat.num_div_den]
    _ = |(q.num : ℚ)| / q.den := by rw [abs_div, abs_of_pos (by positivity : (0:ℚ) < q.den)]
    _ ≤ |(q.num : ℚ)| := div_le_self (abs_nonneg _) hd

theorem X_abs (X : Matrix (Fin N) (Fin N) ℚ) (a b : Fin N) :
    |X a b| ≤ 2 ^ (encRawMat (rawMat X)).length := by
  refine (abs_le_num _).trans ?_
  have h1 := Nat.lt_size_self (X a b).num.natAbs
  have h2 : (X a b).num.natAbs.size ≤ (encRawMat (rawMat X)).length := by
    have := entry_len_le X a b; rw [encRat_length] at this; omega
  have : (X a b).num.natAbs ≤ 2 ^ (encRawMat (rawMat X)).length :=
    h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2)
  exact_mod_cast this

/-! ### Entries of powers and partial sums -/

theorem pow_bound (X : Matrix (Fin N) (Fin N) ℚ) (D : ℕ) (M : ℚ) (hM0 : 0 ≤ M)
    (hint : ∀ a b, X a b * D ∈ Zs) (habs : ∀ a b, |X a b| ≤ M) :
    ∀ i a b, (X ^ i) a b * (D : ℚ) ^ i ∈ Zs ∧ |(X ^ i) a b| ≤ ((N + 1) * M) ^ i := by
  intro i
  induction i with
  | zero =>
    intro a b
    simp only [pow_zero, mul_one, Matrix.one_apply]
    split_ifs
    · exact ⟨Subring.one_mem _, by simp⟩
    · exact ⟨Subring.zero_mem _, by simp⟩
  | succ i ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    constructor
    · rw [Finset.sum_mul]
      refine Subring.sum_mem _ fun j _ => ?_
      have := Subring.mul_mem _ (ih a j).1 (hint j b)
      convert this using 1
      ring
    · calc |∑ j, (X ^ i) a j * X j b| ≤ ∑ j, |(X ^ i) a j * X j b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, ((N + 1) * M) ^ i * M := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul (ih a j).2 (habs j b) (abs_nonneg _) (by positivity)
        _ = N * (((N + 1) * M) ^ i * M) := by simp
        _ ≤ ((N + 1) * M) ^ (i + 1) := by
          rw [pow_succ]
          have : 0 ≤ ((N + 1) * M) ^ i * M := by positivity
          nlinarith

theorem coeff_bound (j : ℕ) : sqrtCoeff j * 4 ^ j ∈ Zs ∧ |sqrtCoeff j| ≤ 1 := by
  rcases j with _ | n
  · simp [sqrtCoeff]
  · have hc := succ_mul_catalan_eq_centralBinom n
    have hb := Nat.succ_mul_centralBinom_succ n
    have hcb : Nat.centralBinom (n + 1) = 2 * (2 * n + 1) * catalan n := by
      have : (n + 1) * Nat.centralBinom (n + 1) = (n + 1) * (2 * (2 * n + 1) * catalan n) := by
        rw [hb, ← hc]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    rw [Nat.centralBinom_eq_two_mul_choose] at hcb
    have hne : (2 * ((n + 1 : ℕ) : ℚ) - 1) = 2 * n + 1 := by push_cast; ring
    have hpos : (0 : ℚ) < 2 * n + 1 := by positivity
    unfold sqrtCoeff
    rw [hne, hcb]
    constructor
    · have : ((2 * (2 * n + 1) * catalan n : ℕ) : ℚ) / (4 ^ (n + 1) * (2 * n + 1)) * 4 ^ (n + 1) =
          ((2 * catalan n : ℕ) : ℚ) := by
        push_cast; field_simp
      rw [this]; exact natCast_mem_Zs _
    · rw [← hcb]
      have h4 : ((2 * (n + 1)).choose (n + 1) : ℚ) ≤ 4 ^ (n + 1) := by
        have := Nat.choose_le_two_pow (2 * (n + 1)) (n + 1)
        have h' : (2 : ℕ) ^ (2 * (n + 1)) = 4 ^ (n + 1) := by rw [pow_mul]; norm_num
        rw [h'] at this
        exact_mod_cast this
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      nlinarith

theorem S_bound (X : Matrix (Fin N) (Fin N) ℚ) (D : ℕ) (R : ℚ) (hR : 1 ≤ R)
    (hpow : ∀ i a b, (X ^ i) a b * (D : ℚ) ^ i ∈ Zs ∧ |(X ^ i) a b| ≤ R ^ i) :
    ∀ i a b, (Sm X i) a b * (4 * (D : ℚ)) ^ i ∈ Zs ∧ |(Sm X i) a b| ≤ (2 * R) ^ i := by
  intro i a b
  have hSa : (Sm X i) a b = ∑ j ∈ Finset.Icc 1 i, sqrtCoeff j * (X ^ j) a b := by
    simp [Sm, Matrix.sum_apply]
  rw [hSa]
  constructor
  · rw [Finset.sum_mul]
    refine Subring.sum_mem _ fun j hj => ?_
    have hji : j ≤ i := (Finset.mem_Icc.1 hj).2
    have e : (4 * (D : ℚ)) ^ i = 4 ^ j * D ^ j * (4 * D) ^ (i - j) := by
      rw [← mul_pow, ← pow_add, Nat.add_sub_cancel' hji]
    rw [e]
    have := Subring.mul_mem _ (Subring.mul_mem _ (coeff_bound j).1 (hpow j a b).1)
      (Subring.pow_mem _ (Subring.mul_mem _ (natCast_mem_Zs 4) (natCast_mem_Zs D)) (i - j))
    convert this using 1
    push_cast; ring
  · calc |∑ j ∈ Finset.Icc 1 i, sqrtCoeff j * (X ^ j) a b|
        ≤ ∑ j ∈ Finset.Icc 1 i, |sqrtCoeff j * (X ^ j) a b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 i, R ^ i := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul]
          have h1 := (coeff_bound j).2
          have h2 := (hpow j a b).2
          have h3 : R ^ j ≤ R ^ i := pow_le_pow_right₀ hR (Finset.mem_Icc.1 hj).2
          calc |sqrtCoeff j| * |(X ^ j) a b| ≤ 1 * R ^ j :=
                mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ ≤ R ^ i := by linarith
      _ = i * R ^ i := by simp
      _ ≤ 2 ^ i * R ^ i := by
          have : (i : ℚ) ≤ 2 ^ i := by exact_mod_cast (Nat.lt_two_pow_self).le
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (2 * R) ^ i := by rw [mul_pow]

end FPT



namespace FPT

variable {N : ℕ}

/-- Size of the entries of the loop state after `i` steps. -/
theorem entry_size (X : Matrix (Fin N) (Fin N) ℚ) (i : ℕ) (e : ℚ)
    (he : e * (4 * (Dn X : ℚ)) ^ i ∈ Zs)
    (habs : |e| ≤ (2 * ((N + 1) * 2 ^ (encRawMat (rawMat X)).length)) ^ i) :
    (encRat e).length ≤ 3 * (i * (2 * (encRawMat (rawMat X)).length + N + 4) + 1) + 3 := by
  set s := (encRawMat (rawMat X)).length
  set T : ℕ := 4 * Dn X
  set W : ℕ := 2 * ((N + 1) * 2 ^ s) * T
  have hT : 0 < T := by have := Dn_pos X; omega
  have hTW : T ≤ W := by
    have : 1 ≤ 2 * ((N + 1) * 2 ^ s) := by have := Nat.one_le_two_pow (n := s); nlinarith
    calc T = 1 * T := (one_mul T).symm
      _ ≤ _ := Nat.mul_le_mul_right T this
  have h1 := encRat_len_le e (T ^ i) (W ^ i) (by positivity)
    (by rw [mem_Zs] at he; obtain ⟨z, hz⟩ := he; exact ⟨z, by rw [← hz]; simp [T]⟩)
    (by
      have : |e| * ((T : ℚ) ^ i) ≤ (2 * ((N + 1) * 2 ^ s)) ^ i * (T : ℚ) ^ i :=
        mul_le_mul_of_nonneg_right habs (by positivity)
      calc |e| * ((T ^ i : ℕ) : ℚ) = |e| * ((T : ℚ) ^ i) := by push_cast; ring
        _ ≤ _ := this
        _ = ((W ^ i : ℕ) : ℚ) := by rw [← mul_pow]; simp only [W]; push_cast; congr 1)
  have h2 : (T ^ i).size ≤ (W ^ i).size := Nat.size_le_size (Nat.pow_le_pow_left hTW i)
  have h3 := size_pow_le W i
  have h4 : W.size ≤ 2 * s + N + 4 := by
    rw [Nat.size_le]
    have hD := Dn_le X
    have hN : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
    calc W = 8 * ((N + 1) * (2 ^ s * Dn X)) := by simp only [W, T]; ring
      _ ≤ 8 * ((N + 1) * (2 ^ s * 2 ^ s)) := by gcongr
      _ < 8 * (2 ^ (N + 1) * (2 ^ s * 2 ^ s)) := by
          apply Nat.mul_lt_mul_of_pos_left _ (by norm_num)
          exact Nat.mul_lt_mul_of_pos_right hN (by positivity)
      _ = 2 ^ (2 * s + N + 4) := by rw [← pow_add, ← pow_add]; rw [show 8 = 2 ^ 3 by rfl, ← pow_add]; ring_nf
  have h5 : i * W.size ≤ i * (2 * s + N + 4) := Nat.mul_le_mul_left i h4
  omega

theorem state_entries (X : Matrix (Fin N) (Fin N) ℚ) (i : ℕ) :
    (encRat (sqrtCoeff i)).length ≤ 3 * (i * (2 * (encRawMat (rawMat X)).length + N + 4) + 1) + 3 ∧
    (∀ a b, (encRat ((X ^ i) a b)).length ≤
      3 * (i * (2 * (encRawMat (rawMat X)).length + N + 4) + 1) + 3) ∧
    (∀ a b, (encRat ((Sm X i) a b)).length ≤
      3 * (i * (2 * (encRawMat (rawMat X)).length + N + 4) + 1) + 3) := by
  set s := (encRawMat (rawMat X)).length
  have hM0 : (0 : ℚ) ≤ 2 ^ s := by positivity
  have hR : (1 : ℚ) ≤ (N + 1) * 2 ^ s := by
    have : (1 : ℚ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    have : (1 : ℚ) ≤ N + 1 := by have := (Nat.cast_nonneg N : (0:ℚ) ≤ N); linarith
    nlinarith
  have hpow := pow_bound X (Dn X) (2 ^ s) hM0 (X_int X) (X_abs X)
  have hS := S_bound X (Dn X) _ hR hpow
  have h2R : ((N : ℚ) + 1) * 2 ^ s ≤ 2 * ((N + 1) * 2 ^ s) := by linarith
  refine ⟨?_, fun a b => ?_, fun a b => ?_⟩
  · apply entry_size X i
    · rw [mul_pow, ← mul_assoc]
      exact Subring.mul_mem _ (coeff_bound i).1 (Subring.pow_mem _ (natCast_mem_Zs _) _)
    · exact (coeff_bound i).2.trans (one_le_pow₀ (by linarith))
  · apply entry_size X i
    · rw [mul_pow, mul_comm ((4 : ℚ) ^ i), ← mul_assoc]
      exact Subring.mul_mem _ (hpow i a b).1 (Subring.pow_mem _ (natCast_mem_Zs 4) _)
    · exact (hpow i a b).2.trans (pow_le_pow_left₀ (by linarith) h2R i)
  · exact entry_size X i _ (hS i a b).1 (hS i a b).2

theorem state_len (X : Matrix (Fin N) (Fin N) ℚ) (i L : ℕ) (hi : i ≤ L) :
    (encState (i, sqrtCoeff i, rawMat (X ^ i), rawMat (Sm X i))).length ≤
      2 * L + 1 + (2 * (3 * (L * (2 * (encRawMat (rawMat X)).length + N + 4) + 1) + 3) + 1 +
        3 * (N * (2 * (N * (2 * (3 * (L * (2 * (encRawMat (rawMat X)).length + N + 4) + 1) + 3)
          + 1)) + 1)) + 1) := by
  obtain ⟨h1, h2, h3⟩ := state_entries X i
  have hE : 3 * (i * (2 * (encRawMat (rawMat X)).length + N + 4) + 1) + 3 ≤
      3 * (L * (2 * (encRawMat (rawMat X)).length + N + 4) + 1) + 3 := by
    have := Nat.mul_le_mul_right (2 * (encRawMat (rawMat X)).length + N + 4) hi; omega
  have hP := encRawMat_len_le (X ^ i) _ (fun a b => (h2 a b).trans hE)
  have hSm := encRawMat_len_le (Sm X i) _ (fun a b => (h3 a b).trans hE)
  simp only [encState, length_encPair, encUnary_apply, List.length_replicate]
  omega

/-! ### The loop on arbitrary inputs -/

def Bm (x : RawMat × ℚ) : Matrix (Fin x.1.length) (Fin x.1.length) ℚ := fun i j => getE x.1 i j

def Xm (k : ℕ) (x : RawMat × ℚ) : Matrix (Fin x.1.length) (Fin x.1.length) ℚ :=
  1 - (1 / (x.1.length : ℚ)) • ((machR (precR x.1.length x.2) / ((k : ℚ) + 1)) • Bm x +
    (1 - machR (precR x.1.length x.2) / ((k : ℚ) + 1)) • (1 : Matrix _ _ ℚ))

theorem parF_eq (k : ℕ) (x : RawMat × ℚ) : parF k x = (x.1.length, rawMat (Xm k x)) := by
  simp only [parF, Xm]
  rw [xMat_eq _ _ (Bm x) (fun i j => rfl)]

theorem initF_eq (x : RawMat × ℚ) : initF x = (0, -1, rawMat (1 : Matrix (Fin x.1.length) (Fin x.1.length) ℚ),
      rawMat (0 : Matrix (Fin x.1.length) (Fin x.1.length) ℚ)) := by
  simp only [initF]
  congr 3
  · exact mk_eq_rawMat _ _ fun i j => by simp [idE, Matrix.one_apply, Fin.ext_iff]
  · exact mk_eq_rawMat _ _ fun i j => by simp

def sizeF (k : ℕ) (x : RawMat × ℚ) : ℕ :=
  2 * cntF x + 1 + (2 * (3 * (cntF x * (2 * (encRawMat (parF k x).2).length + x.1.length + 4) + 1) + 3) + 1 +
    3 * (x.1.length * (2 * (x.1.length * (2 * (3 * (cntF x * (2 * (encRawMat (parF k x).2).length +
      x.1.length + 4) + 1) + 3) + 1)) + 1)) + 1)

theorem sizeF_pb (k : ℕ) : PolyBounded (fun x => (encIn x).length) (sizeF k) := by
  have hL : PolyBounded (fun x => (encIn x).length) cntF := cntF_pt.polyBounded
  have hs : PolyBounded (fun x => (encIn x).length) (fun x => (encRawMat (parF k x).2).length) :=
    ((snd encUnary encRawMat).comp (parF_pt k)).polyBounded_length
  have hN : PolyBounded (fun x => (encIn x).length) (fun x : RawMat × ℚ => x.1.length) := by
    have h : ComputableInPolyTime (fun x : RawMat × ℚ => x.1.length) encIn encUnary := by
      unfold encIn encRawMat; fun_prop
    exact h.polyBounded
  have c : ∀ n : ℕ, PolyBounded (fun x : RawMat × ℚ => (encIn x).length) (fun _ => n) :=
    fun n => .const n
  have hG := (((c 2).mul hs).add hN).add (c 4)
  have hE := ((c 3).mul ((hL.mul hG).add (c 1))).add (c 3)
  have hM := hN.mul (((c 2).mul (hN.mul (((c 2).mul hE).add (c 1)))).add (c 1))
  exact ((((c 2).mul hL).add (c 1)).add (((((c 2).mul hE).add (c 1)).add ((c 3).mul hM)).add (c 1)))

theorem iter_pt (k : ℕ) : ComputableInPolyTime
    (fun x => (stepF (parF k x))^[cntF x] (initF x)) encIn encState :=
  (iterateWith_spec (parF_pt k) cntF_pt initF_pt stepF_pt
    (fun x i st => st = (i, sqrtCoeff i, rawMat (Xm k x ^ i), rawMat (Sm (Xm k x) i)))
    (fun x => by rw [initF_eq]; simp [sqrtCoeff, Sm])
    (fun x i st _ h => by rw [h, parF_eq, stepF_inv])
    (sizeF_pb k)
    (fun x i st hi h => by
      rw [h]
      have := state_len (Xm k x) i (cntF x) hi
      simpa only [sizeF, parF_eq] using this)).1

theorem rawF_pt (k : ℕ) : ComputableInPolyTime (rawF k) encIn encRawMat :=
  postF_pt.comp (g := fun x => (x, (stepF (parF k x))^[cntF x] (initF x))) (id'.prod (iter_pt k))

end FPT

open FPT in
theorem solution (k : ℕ) (hk : 5 ≤ k) :
    ∃ f : RawMat × ℚ → RawMat,
      ComputableInPolyTime f (encPair encRawMat Encoding.encRat) encRawMat ∧
      ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℚ), (ratToReal B).PosSemidef → (∀ i, B i i = 1) →
        ∀ μ : ℚ, 0 < μ → μ ≤ 1 → f (rawMat B, μ) = rawMat (scoreFactor k N B μ) :=
  ⟨rawF k, rawF_pt k, fun N B _ _ μ _ _ =>
    rawF_eq k (rawMat B) μ B (by simp [rawMat]) (fun i j => getE_rawMat B i j)⟩
