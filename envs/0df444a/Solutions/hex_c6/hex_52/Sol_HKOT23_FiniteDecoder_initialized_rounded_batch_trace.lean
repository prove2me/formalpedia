-- Prove2me | solution 1 for HKOT23.FiniteDecoder.initialized_rounded_batch_trace
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T10:41:51.647383+00:00
-- url     : https://prove2.me/submissions/bdd689d0-4a3f-408b-a68a-f1339c48bd8f

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Theorems.hex_6b.hex_f5.Thm_HKOT23_FiniteDecoder_rounded_batch_power_arithmetic_trace
import Theorems.hex_ae.hex_4f.Thm_HKOT23_FiniteDecoder_constant_word_prelude
import Theorems.hex_cb.hex_f1.Thm_HKOT23_FiniteDecoder_offset_word_columns

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

open QAlgorithms Section5Verified.HermiteArithmetic HKOT23.FiniteDecoder

private theorem run_append' (u : ℕ → ℤ) (a b : List Instruction) :
    run u (a++b) = run (run u a) b := by simp [run,List.foldl_append]

private theorem safe_append' (w : ℕ) (u : ℕ → ℤ) (a b : List Instruction) :
    safe w u (a++b) ↔ safe w u a ∧ safe w (run u a) b := by
  induction a generalizing u with
  | nil => simp [safe,run]
  | cons i l ih => simp [safe,run,ih,and_assoc]

open Classical in
theorem solution (N b L h hb f v w : ℕ)
    (num : Qubits h → Section5IntegerMatrix (2^b))
    (loc : Fin (2^hb) → Fin L → Fin h → Fin N) (bits : Fin (2^hb) → Fin b → Fin N)
    (hnum : ∀ s i j, ((num s).re i j).natAbs ≤ 5 ∧ ((num s).im i j).natAbs ≤ 5) :
    let d : ℕ := 2^b
    let m : ℕ := 2^hb
    let M : ℕ := (10*d)^L
    let S : ℕ := 2^f
    let D : ℕ := 5^(2*L)
    let O : ℕ := 2^(f+hb)
    let G : ℕ := S*(2*(M*M))
    let B : ℕ := (d+1)*(m*G)+O
    let P : ℕ := (2*d*B)^v
    let bias : ℕ := 2^(w-1)
    5 < 2^w → M < 2^w → 2*(M*M) < 2^w → G+1 < 2^w → 2*D ≤ 2^w →
    m*G < 2^w → B < 2^w → P < bias → P+bias < 2^w → 2*((2*d)*(P*P)) < 2^w →
    ∃ (code : List Instruction) (ore oim : Fin d → ℕ),
      code.length ≤ 7+m*(L*2*d*d*(2*2^h)+9*d^3*L+26*d*d)+2*d*d*(m+2) +
        (9*d^3*v + d*(4*d) + (2*d+3)*d) + 2*d ∧
      ∀ y : Qubits N,
        let u : ℕ → ℤ := fun i => if hi : i < N then if y ⟨i,hi⟩ then -1 else 0 else 0
        let W (t : Fin m) :=
          (List.ofFn (fun j : Fin L => num (fun i => y (loc t j i)))).foldl
            (fun A B => B.mul A) (Section5IntegerMatrix.one d)
        let k (t : Fin m) := bitsEquivFin b (fun i => y (bits t i))
        let Round (a : ℤ) := if a < 0 then -((S:ℤ)*(-a)/(D:ℤ)) else (S:ℤ)*a/(D:ℤ)
        let Gm (t : Fin m) : Section5IntegerMatrix d :=
          ⟨fun i j => Round ((W t).re i (k t)*(W t).re j (k t)+(W t).im i (k t)*(W t).im j (k t)),
           fun i j => Round ((W t).im i (k t)*(W t).re j (k t)-(W t).re i (k t)*(W t).im j (k t))⟩
        let T : Section5IntegerMatrix d :=
          ⟨fun i j => ((d:ℤ)+1)*(∑ t, (Gm t).re i j) + (if i=j then -(O:ℤ) else 0),
           fun i j => ((d:ℤ)+1)*(∑ t, (Gm t).im i j)⟩
        let Y := T.power v
        safe w u code ∧
          ∃ j : Fin d, (∀ k, Y.columnScore k ≤ Y.columnScore j) ∧ ∀ i,
            (-(bias:ℤ) ≤ Y.re i j ∧ run u code (ore i) = Y.re i j+(bias:ℤ)) ∧
            (-(bias:ℤ) ≤ Y.im i j ∧ run u code (oim i) = Y.im i j+(bias:ℤ)) := by
  intro d m M S D O G B P bias h5 hM hProd hG hD hSum hB hP hOff hScore
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hmpos : 0 < m := by dsimp [m]; positivity
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hOpos : 0 < O := by dsimp [O]; positivity
  have hGpos : 0 < G := by dsimp [G,S,M]; positivity
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hWC : d+1 ≤ B := by
    change d+1 ≤ (d+1)*(m*G)+O
    have Hpos : 0 < m*G := Nat.mul_pos hmpos hGpos
    exact (Nat.le_mul_of_pos_right _ Hpos).trans (Nat.le_add_right ..)
  have hO : O ≤ B := Nat.le_add_left _ _
  have hS : S ≤ G := by
    change S ≤ S*(2*(M*M))
    exact Nat.le_mul_of_pos_right _ (by dsimp [M]; positivity)
  let c : Fin 7 → ℤ := ![0,1,S,D,d+1,-(O:ℤ),bias]
  have hc : ∀ i, (c i).natAbs < 2^w := by
    have hD' : D < 2^w := by omega
    intro i
    fin_cases i
    · change (0:ℤ).natAbs < _; simpa using Nat.lt_of_le_of_lt (by decide : 0 ≤ 5) h5
    · change (1:ℤ).natAbs < _; simpa using Nat.lt_of_le_of_lt (by decide : 1 ≤ 5) h5
    · change (S:ℤ).natAbs < _; simpa using hS.trans_lt (show G < 2^w by omega)
    · change (D:ℤ).natAbs < _; simpa using hD'
    · change (((d:ℤ)+1).natAbs < _)
      norm_cast
      exact hWC.trans_lt hB
    · change (-(O:ℤ)).natAbs < _; simpa using hO.trans_lt hB
    · change (bias:ℤ).natAbs < _; simpa using (Nat.le_add_left bias P).trans_lt hOff
  obtain ⟨init,hlen,hinit⟩ := constant_word_prelude N w 7 c hc
  let r := N+7
  let ar (i j : Fin d) : ℕ := if i=j then N+1 else N
  let ai (_ _ : Fin d) : ℕ := N
  have hAddr (i j : Fin d) : ar i j < r ∧ ai i j < r := by
    dsimp [r,ar,ai]; split <;> omega
  have ha (t : Fin m) (j : Fin L) (i : Fin h) : (loc t j i).val < r :=
    (loc t j i).isLt.trans_le (Nat.le_add_right ..)
  have hb' (t : Fin m) (i : Fin b) : (bits t i).val < r :=
    (bits t i).isLt.trans_le (Nat.le_add_right ..)
  obtain ⟨prog,re,im,hsize,had,hprog⟩ := rounded_batch_power_arithmetic_trace b L h m num
    (fun t j i => loc t j i) (fun t i => bits t i) ar ai r N (N+2) (N+3) (N+4) (N+5)
    S D (d+1) O w v (by dsimp [r]; omega) (by dsimp [r]; omega) (by dsimp [r]; omega)
    (by dsimp [r]; omega) (by dsimp [r]; omega) hAddr ha hb' hnum
    hBpos h5 hM hProd hG hD hSum hB ((Nat.le_add_right P bias).trans_lt hOff) hScore
  let next := r+prog.length
  have hbias : N+6 < next := by dsimp [next,r]; omega
  obtain ⟨last,re',im',hsize',_,hlast⟩ := offset_word_columns re im next (N+6) P w hbias had hOff
  refine ⟨init++prog++last,re',im',?_,?_⟩
  · rw [List.length_append,List.length_append,hlen]
    have H := Nat.add_le_add (Nat.add_le_add_left hsize 7) hsize'
    simpa only [Nat.add_assoc] using H
  intro y u W k Round Gm T Y
  let z := run u init
  obtain ⟨hInitSafe,hkeep,hw⟩ := hinit u
  change ∀ i : Fin 7, z (N+i) = c i at hw
  have hz : z N = 0 := hw 0
  have hOne : z (N+1) = 1 := hw 1
  have hScale : z (N+2) = S := hw 2
  have hDen : z (N+3) = D := hw 3
  have hMult : z (N+4) = (d:ℤ)+1 := hw 4
  have hOffset : z (N+5) = -(O:ℤ) := hw 5
  have hBias : z (N+6) = bias := hw 6
  have hId (i j : Fin d) : z (ar i j) = (Section5IntegerMatrix.one d).re i j ∧
      z (ai i j) = (Section5IntegerMatrix.one d).im i j := by
    by_cases h : i=j <;> simp [Section5IntegerMatrix.one,ar,ai,Matrix.one_apply,h,hz,hOne]
  have hneg (i : Fin N) : decide (z i < 0) = y i := by
    change decide (run u init i < 0) = y i
    rw [hkeep _ i.isLt]
    dsimp [u]
    simp only [dif_pos i.isLt]
    cases y i <;> decide
  obtain ⟨hSafe,hpres,j,hj,href⟩ := hprog z hz hId (by simp [hScale])
    (by rw [hDen]; exact_mod_cast hDpos) (by simp [hDen])
    (by rw [hMult,← Nat.cast_one,← Nat.cast_add,Int.natAbs_natCast]) (by simp [hOffset])
  have E₁ : ∀ (t : Fin m) (j : Fin L), (fun i => decide (z ((loc t j i).val) < 0)) = (fun i => y (loc t j i)) :=
    fun t j => funext (fun i => hneg (loc t j i))
  have E₂ : ∀ t : Fin m, (fun i => decide (z ((bits t i).val) < 0)) = (fun i => y (bits t i)) :=
    fun t => funext (fun i => hneg (bits t i))
  simp only [hScale,hDen,hMult,hOffset,E₁,E₂] at hj href
  have hyRe (i : Fin d) : run z prog (re i) = Y.re i j := by
    simpa only [Y,T,Gm,W,k,Round,Bool.false_eq_true, if_false, if_true] using (href i).1.1
  have hyIm (i : Fin d) : run z prog (im i) = Y.im i j := by
    simpa only [Y,T,Gm,W,k,Round,Bool.true_eq,Bool.false_eq_true,if_false,if_true] using (href i).1.2
  have hyBound (i : Fin d) : (Y.re i j).natAbs ≤ P ∧ (Y.im i j).natAbs ≤ P := by
    simpa only [Y,T,Gm,W,k,Round,Bool.false_eq_true, if_false, if_true] using (href i).2
  have hBias' : run z prog (N+6) = (2:ℤ)^(w-1) := by
    rw [hpres _ (by dsimp [r]; omega),hBias]
    simp [bias]
  obtain ⟨hLast,_,hOut⟩ := hlast (run z prog) hBias' (fun i => by
    rw [hyRe,hyIm]; exact hyBound i)
  rw [safe_append',run_append',safe_append']
  refine ⟨⟨⟨hInitSafe,hSafe⟩,hLast⟩,j,?_,?_⟩
  · simpa only [Y,T,Gm,W,k,Round,Bool.false_eq_true, if_false, if_true] using hj
  · intro i
    have H (a : ℤ) (ha : a.natAbs ≤ P) : -(bias:ℤ) ≤ a := by
      have E : |a| ≤ (bias:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast ha.trans hP.le
      exact (abs_le.mp E).1
    rw [run_append',run_append']
    refine ⟨⟨H _ (hyBound i).1,?_⟩,⟨H _ (hyBound i).2,?_⟩⟩
    · simpa only [hyRe,bias,Nat.cast_pow,Nat.cast_ofNat] using (hOut i).1
    · simpa only [hyIm,bias,Nat.cast_pow,Nat.cast_ofNat] using (hOut i).2
