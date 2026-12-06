-- Prove2me | solution 1 for ssc_d1_packing_parameters
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:48.230838+00:00
-- url     : https://prove2.me/submissions/3e163573-97cb-42cf-8cf7-5980c95c3472

import Definitions.hex_d8.hex_0b.Def_SscParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option maxRecDepth 8192
private theorem expSlack (b : ℕ) (hb : 20≤b) : 100*(b+1)≤2^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ]
    omega

theorem solution (s L M a : ℕ) (large : 10000≤L) (floorLog : 2^(L-1)≤s) (ceilLog : s≤2^L)
    (active : Ssc.D1.leafThreshold s L<M) (cap : a≤4*(L/Ssc.D1.taperDenominator)) :
    let Δ := ⌈(s:ℝ)^(9/10:ℝ)⌉₊
    let array := 64^a*64^a
    L^2≤s ∧ 2*array^2*Δ≤M ∧ array*2^a≤M ∧ 2*2^a≤Δ ∧ (2^a)^1000≤s ∧ array^1000≤s := by
  dsimp only
  let b := L/100
  let B := (2:ℕ)^b
  have b100 : 100≤b := by dsimp [b]; omega
  have bands : 100*b≤L ∧ L<100*(b+1) := by dsimp [b]; omega
  have Lsmall : L≤B := bands.2.le.trans (expSlack b (by omega))
  have Btwo : 2≤B := by
    calc 2 = 2^(1:ℕ) := by decide
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega : 1≤b)
  have Bpos : 0<B := by omega
  have B1 : 1≤B := by omega
  have low : B^99≤s := by
    dsimp only [B]
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega : b*99≤L-1)).trans floorLog
  have high : s≤B^101 := by
    dsimp only [B]
    rw [←pow_mul]
    exact ceilLog.trans (Nat.pow_le_pow_right (by decide) (by omega : L≤b*101))
  have bound : a≤4*(L/131072) := cap
  have used : L/131072*131072≤L := Nat.div_mul_le_self L 131072
  have ab : 24*a≤b := by omega
  have aL : 12000*a≤L-1 := by omega
  have Bscale : (1:ℝ)≤B := by exact_mod_cast B1
  have Bnon : (0:ℝ)≤B := by positivity
  have dp : (9/10:ℝ)≥0 := by norm_num
  have compare (h k : ℕ) (ord : (h:ℝ)*(9/10)≤k) :
      ((B:ℝ)^h)^(9/10:ℝ) ≤ (B:ℝ)^k := by
    rw [←Real.rpow_natCast B h,←Real.rpow_mul Bnon,←Real.rpow_natCast B k]
    exact Real.rpow_le_rpow_of_exponent_le Bscale ord
  let Δ := ⌈(s:ℝ)^(9/10:ℝ)⌉₊
  have dHi : Δ≤B^91 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast high) dp).trans (compare 101 91 (by norm_num))
  have dLoR : (B:ℝ)^2 ≤ (s:ℝ)^(9/10:ℝ) := by
    calc
      _ = (B:ℝ)^(2:ℝ) := by norm_num
      _ ≤ (B:ℝ)^((99:ℝ)*(9/10)) := Real.rpow_le_rpow_of_exponent_le Bscale (by norm_num)
      _ = ((B:ℝ)^99)^(9/10:ℝ) := by rw [Real.rpow_mul Bnon]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast low) dp
  have dLo : B^2≤Δ := by exact_mod_cast dLoR.trans (Nat.le_ceil _)
  have cap98 : B^98≤M := by
    apply Nat.le_of_mul_le_mul_right _ Bpos
    calc B^98*B = B^99 := (pow_succ B 98).symm
         _ ≤ s := low
         _ ≤ L.sqrt*M := (ceilDiv_le_iff_le_mul (Nat.sqrt_pos.mpr (by omega))).mp active.le
         _ ≤ M*B := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ ((Nat.sqrt_le_self L).trans Lsmall)
  have arrEq : (64:ℕ)^a*64^a=2^(12*a) := by
    rw [show (64:ℕ)=2^6 by decide,←pow_mul,←pow_add]; congr 1; omega
  have arr2 : ((64:ℕ)^a*64^a)^2≤B := by
    rw [arrEq,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega : (12*a)*2≤b)
  have room : (64:ℕ)^a*64^a*2^a≤B := by
    rw [arrEq,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega : 12*a+a≤b)
  have packet : 2^a≤B := Nat.pow_le_pow_right (by decide) (by omega : a≤b)
  refine ⟨(Nat.pow_le_pow_left Lsmall 2).trans ((Nat.pow_le_pow_right B1 (by decide : 2≤99)).trans low),?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ B*B*B^91 := Nat.mul_le_mul (Nat.mul_le_mul Btwo arr2) dHi
      _ = B^93 := by ring
      _ ≤ M := (Nat.pow_le_pow_right B1 (by decide : 93≤98)).trans cap98
  · exact room.trans ((Nat.le_self_pow (by decide : 98≠0) B).trans cap98)
  · exact (Nat.mul_le_mul Btwo packet).trans ((show B*B=B^2 by ring).le.trans dLo)
  · rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega : a*1000≤L-1)).trans floorLog
  · rw [arrEq,←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 12*a*1000≤L-1)).trans floorLog
