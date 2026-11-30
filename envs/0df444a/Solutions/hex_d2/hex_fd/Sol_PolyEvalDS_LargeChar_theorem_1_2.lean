-- Prove2me | solution 1 for PolyEvalDS.LargeChar.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:57:27.334059+00:00
-- url     : https://prove2.me/submissions/926d7a5e-d575-4006-9151-807599bec7c0

import Mathlib
import Definitions.hex_18.hex_13.Def_PolyEvalDS_LargeChar_Formula
import Definitions.hex_5d.hex_2b.Def_PolyEvalDS_LargeChar_Encoding
import Definitions.hex_b7.hex_ec.Def_PolyEvalDS_LargeChar_Datastructure
import Definitions.hex_0c.hex_ba.Def_PolyEvalDS_LargeChar_Params
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_a2.hex_2c.Thm_FptBridge_poly_foldl
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
import Theorems.hex_3f.hex_ee.Thm_FptBridge_fpt_of_poly
import Definitions.hex_af.hex_21.Def_PolyEvalDS_LargeChar_Recursions
namespace PEDS
open PolyEvalDS.LargeChar
def jOf (d B : ℕ) : ℕ := (Nat.size (Nat.size B) - Nat.size (Nat.size (Nat.size B) + Nat.size d)) / 2
def mOf (d B : ℕ) : ℕ := (Nat.size B + 2 ^ jOf d B - 1) / 2 ^ jOf d B
def plan0 (d B : ℕ) : ℕ × ℕ :=
  if 1024 * Nat.size d < Nat.size B then (2 ^ mOf d B, 2 ^ jOf d B)
  else (Nat.sqrt (d * B) + 1, 2)
def Dg0 (d B : ℕ) : ℕ := ((plan0 d B).2 - 1) * d
def nextB0 (d B : ℕ) : ℕ :=
  ((plan0 d B).1 - 1) * (∑ i ∈ Finset.range ((plan0 d B).2 - 1), Dg0 d B ^ i) +
    B / (plan0 d B).1 ^ ((plan0 d B).2 - 1) * Dg0 d B ^ ((plan0 d B).2 - 1)
def active0 (d t B : ℕ) : Prop := t < B ∧ nextB0 d B < B
instance (d t B : ℕ) : Decidable (active0 d t B) := by unfold active0; infer_instance
def bseq (d t B0 : ℕ) : ℕ → ℕ
  | 0 => B0
  | i + 1 => if active0 d t (bseq d t B0 i) then nextB0 d (bseq d t B0 i) else bseq d t B0 i
def nprod (d t B0 : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => nprod d t B0 i *
      (if active0 d t (bseq d t B0 i) then Dg0 d (bseq d t B0 i) + 1 else 1)
noncomputable def Qf (c₁ c₂ : ℝ) (p d : ℕ) (ε : ℝ) : ℝ :=
  (c₁ * (d : ℝ)) ^ (Real.logb 2 (Real.log (Real.log p)) + Real.logb 2 (Real.log d) -
    Real.logb 2 ε + c₂) * Real.log p
noncomputable def zM (d x : ℕ) : ℝ := (Nat.size x : ℝ) / ((Nat.size (Nat.size x) : ℝ) + Nat.size d)
def md (q : ℕ) : ℕ := if q = 0 then 1 else q
def rng {α : Type} (bud : List α) (s : ℕ) : List ℕ :=
  (List.range bud.length).filter (fun i => decide (i < s))
def powW {α : Type} (bud : List α) (x e : ℕ) : ℕ := (rng bud e).foldl (fun acc _ => acc * x) 1
def isqStep (N : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if (st.1 + st.2) / 2 * ((st.1 + st.2) / 2) ≤ N then ((st.1 + st.2) / 2, st.2)
  else (st.1, (st.1 + st.2) / 2)
def isqW {α : Type} (bud : List α) (N : ℕ) : ℕ :=
  ((rng bud (Nat.size N + 1)).foldl (fun st _ => isqStep N st) (0, N + 1)).1
def planW {α : Type} (bud : List α) (d B : ℕ) : ℕ × ℕ :=
  if 1024 * Nat.size d < Nat.size B then
    (powW bud 2 ((Nat.size B + powW bud 2 (jOf d B) - 1) / powW bud 2 (jOf d B)),
      powW bud 2 (jOf d B))
  else (isqW bud (d * B) + 1, 2)
def DgW {α : Type} (bud : List α) (d B : ℕ) : ℕ := ((planW bud d B).2 - 1) * d
def geomW {α : Type} (bud : List α) (D r : ℕ) : ℕ := (rng bud (r - 1)).foldl (fun acc _ => acc * D + 1) 0
def nextBW {α : Type} (bud : List α) (d B : ℕ) : ℕ :=
  ((planW bud d B).1 - 1) * geomW bud (DgW bud d B) (planW bud d B).2 +
    B / powW bud (planW bud d B).1 ((planW bud d B).2 - 1) *
      powW bud (DgW bud d B) ((planW bud d B).2 - 1)
def activeW {α : Type} (bud : List α) (d t B : ℕ) : Bool :=
  decide (t < B) && decide (nextBW bud d B < B)
def bstepW {α : Type} (bud : List α) (d t B : ℕ) : ℕ := if activeW bud d t B then nextBW bud d B else B
def nchildW {α : Type} (bud : List α) (d t B : ℕ) : ℕ := if activeW bud d t B then DgW bud d B + 1 else 1
def bseqW {α : Type} (bud : List α) (d t B0 : ℕ) : ℕ → ℕ
  | 0 => B0
  | i + 1 => bstepW bud d t (bseqW bud d t B0 i)
def nprodW {α : Type} (bud : List α) (d t B0 : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => nprodW bud d t B0 i * nchildW bud d t (bseqW bud d t B0 i)
def cnt {α : Type} (bud : List α) (d t B0 : ℕ) : ℕ × ℕ :=
  (List.range bud.length).foldl
    (fun st _ => (bstepW bud d t st.1, st.2 * nchildW bud d t st.1)) (B0, 1)
def digitsW {α : Type} (bud : List α) (β r a : ℕ) : List ℕ :=
  ((rng bud (r - 1)).foldl (fun st _ => (st.1 / β, st.1 % β :: st.2)) (a, ([] : List ℕ))).1 ::
    ((rng bud (r - 1)).foldl (fun st _ => (st.1 / β, st.1 % β :: st.2)) (a, ([] : List ℕ))).2
def horner (k : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun acc x => acc * k + x) 0
def subM (q a b : ℕ) : ℕ := (a % q + q - b % q) % q
def prodM (q : ℕ) (xs : List ℕ) : ℕ := xs.foldl (fun s x => s * x % q) (1 % q)
def powM (q x e : ℕ) : ℕ :=
  (Nat.bits e).reverse.foldl (fun acc b => if b then acc * acc % q * x % q else acc * acc % q) (1 % q)
def coefW {α : Type} (bud : List α) (q β D k : ℕ) : ℕ :=
  prodM q (((rng bud (D + 1)).filter (fun l => decide (l ≠ k))).map (subM q β)) *
    powM q (prodM q (((rng bud (D + 1)).filter (fun l => decide (l ≠ k))).map (subM q k))) (q - 2) % q
def stepPts (w : List Bool) (pad : List Unit) (p d B : ℕ) (pts : List (List ℕ × ℕ)) :
    List (List ℕ × ℕ) :=
  pts.flatMap (fun xc => ((rng pad (DgW w d B + 1)).map
      (fun k => (k, coefW pad (md p) (planW w d B).1 (DgW w d B) k))).map
    (fun kc => (xc.1.map (fun a => min (horner kc.1 (digitsW w (planW w d B).1 (planW w d B).2 a))
        (nextBW w d B)), xc.2 * kc.2 % md p)))
def lstep (w : List Bool) (pad : List Unit) (p d t : ℕ) (st : ℕ × List (List ℕ × ℕ)) :
    ℕ × List (List ℕ × ℕ) :=
  if activeW w d t st.1 && decide (nchildW w d t st.1 * st.2.length ≤ pad.length) then
    (nextBW w d st.1, stepPts w pad p d st.1 st.2)
  else st
def runA (w : List Bool) (pad : List Unit) (p d t B0 : ℕ) (a : List ℕ) : ℕ × List (List ℕ × ℕ) :=
  (List.range (pad.length + w.length)).foldl (fun st _ => lstep w pad p d t st) (B0, [(a, 1 % md p)])
def decStep (st : Bool × ℕ × ℕ × List ℕ) (b : Bool) : Bool × ℕ × ℕ × List ℕ :=
  if st.1 then (false, st.2.1 + (if b then st.2.2.1 else 0), st.2.2.1 * 2, st.2.2.2)
  else if b then (true, st.2.1, st.2.2.1, st.2.2.2)
  else (false, 0, 1, st.2.1 :: st.2.2.2)
def decodeNats (w : List Bool) : List ℕ := (w.foldl decStep (false, 0, 1, [])).2.2.2.reverse
def linForm : ℕ → List ℕ → AF ℕ
  | _, [] => .const 0
  | i, c :: cs => .add (.mul (.const c) (.var i)) (linForm (i + 1) cs)
def encPtL (x : List ℕ) : List Bool := encList encNat x
def outW (pts : List (List ℕ × ℕ)) : List Bool :=
  encList encPtL (pts.map Prod.fst) ++ encAF (linForm 0 (pts.map Prod.snd))
def fW (x : List Bool × List Unit) : List Bool :=
  outW (runA x.1 x.2 ((decodeNats x.1)[0]?.getD 0) ((decodeNats x.1)[2]?.getD 0)
    ((decodeNats x.1)[4]?.getD 0) ((decodeNats x.1)[3]?.getD 0) ((decodeNats x.1).drop 6)).2
def kfW (w : List Bool) : ℕ :=
  Nat.size (cnt w ((decodeNats w)[2]?.getD 0) ((decodeNats w)[4]?.getD 0) ((decodeNats w)[3]?.getD 0)).2
end PEDS
namespace PEDS
theorem a1_lin_pow (n : ℕ) (hn : 10 ≤ n) : 64 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega
theorem a1_formula_upper (β r D B : ℕ) (hr : 1 ≤ r) (hD : 1 ≤ D) (hB : B < β ^ r) :
    (β - 1) * (∑ i ∈ Finset.range (r - 1), D ^ i) + B / β ^ (r - 1) * D ^ (r - 1) ≤
      (β - 1) * r * D ^ (r - 1) := by
  have hsum : (∑ i ∈ Finset.range (r - 1), D ^ i) ≤ (r - 1) * D ^ (r - 1) := by
    have := Finset.sum_le_card_nsmul (Finset.range (r - 1)) (fun i => D ^ i) (D ^ (r - 1))
      (fun i hi => pow_le_pow_right₀ hD (by simp at hi; omega))
    simpa using this
  have hβpos : 0 < β ^ (r - 1) := by
    rcases Nat.eq_zero_or_pos β with h | h
    · subst h; rcases Nat.eq_zero_or_pos (r - 1) with h' | h'
      · rw [h']; norm_num
      · exfalso; rw [zero_pow (by omega)] at hB; omega
    · positivity
  have hq : B / β ^ (r - 1) ≤ β - 1 := by
    have : B / β ^ (r - 1) < β := by
      rw [Nat.div_lt_iff_lt_mul hβpos]
      have : β ^ r = β * β ^ (r - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [← this]; exact hB
    omega
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  calc (β - 1) * (∑ i ∈ Finset.range k, D ^ i) + B / β ^ k * D ^ k
      ≤ (β - 1) * (k * D ^ k) + (β - 1) * D ^ k := by
        gcongr
    _ = (β - 1) * (k + 1) * D ^ k := by ring
theorem a1_formula_lower (β r D B : ℕ) (hr : 2 ≤ r) :
    β - 1 ≤ (β - 1) * (∑ i ∈ Finset.range (r - 1), D ^ i) + B / β ^ (r - 1) * D ^ (r - 1) := by
  have : 1 ≤ ∑ i ∈ Finset.range (r - 1), D ^ i := by
    have := Finset.single_le_sum (f := fun i => D ^ i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.2 (show 0 < r - 1 by omega))
    simpa using this
  calc β - 1 = (β - 1) * 1 := by ring
    _ ≤ (β - 1) * (∑ i ∈ Finset.range (r - 1), D ^ i) := Nat.mul_le_mul_left _ this
    _ ≤ _ := Nat.le_add_right _ _
theorem a1_sqrt_le (a b : ℝ) (ha : 0 ≤ a) (_hb : 0 ≤ b) (h : a ^ 2 ≤ b) : a ≤ Real.sqrt b := by
  calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
    _ ≤ Real.sqrt b := Real.sqrt_le_sqrt h
theorem a1_A (L h r m L' : ℕ) (hr1 : 1 ≤ r) (hr2h : r ^ 2 * h ≤ 2 * L)
    (hr2l : L < 4 * r ^ 2 * h) (h20 : 20 ≤ h) (hL : 1000 ≤ L) (hmr2 : m * r ≤ L + r - 1)
    (hL'up : L' ≤ m + h * r) : L' ^ 2 ≤ 16 * L * h := by
  have h10 : 10 * r ^ 2 ≤ L := by nlinarith
  have h100 : 100 * r ≤ L := by nlinarith
  have h1 : r * L' ≤ L + r + r ^ 2 * h := by
    have := Nat.mul_le_mul_left r hL'up
    have e : r * (m + h * r) = m * r + r ^ 2 * h := by ring
    omega
  have h2 : (L + r + r ^ 2 * h) ^ 2 ≤ 16 * L * (r ^ 2 * h) := by
    obtain ⟨u, hu⟩ : ∃ u, u = r ^ 2 * h := ⟨_, rfl⟩
    rw [← hu]
    have hu1 : L < 4 * u := by rw [hu]; linarith
    have hu2 : u ≤ 2 * L := by rw [hu]; exact hr2h
    clear hu hr2h hr2l h10 hmr2 hL'up h1
    zify at hu1 hu2 h100 ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 hu1.le) (sub_nonneg.2 hu2)]
  have h3 : r ^ 2 * L' ^ 2 ≤ r ^ 2 * (16 * L * h) := by
    calc r ^ 2 * L' ^ 2 = (r * L') ^ 2 := by ring
      _ ≤ (L + r + r ^ 2 * h) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ 16 * L * (r ^ 2 * h) := h2
      _ = r ^ 2 * (16 * L * h) := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)
theorem a1_B (L L' m r h : ℕ) (hmr1 : L ≤ m * r) (hr2h : r ^ 2 * h ≤ 2 * L) (hh : 1 ≤ h)
    (hL'low : m ≤ L') : L ≤ 2 * L' ^ 2 := by
  have e1 : L ^ 2 ≤ (m * r) ^ 2 := Nat.pow_le_pow_left hmr1 2
  have e2 : r ^ 2 ≤ 2 * L := le_trans (Nat.le_mul_of_pos_right _ hh) hr2h
  have e3 : L ≤ 2 * m ^ 2 := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · omega
    · have : L * L ≤ L * (2 * m ^ 2) := by nlinarith
      exact Nat.le_of_mul_le_mul_left this h0
  have : m ^ 2 ≤ L' ^ 2 := Nat.pow_le_pow_left hL'low 2
  omega
theorem a1_real_D (D d r L S s : ℕ) (hD : D = (r - 1) * d) (hr1 : 1 ≤ r) (hd : 1 ≤ d)
    (hr2h : r ^ 2 * (S + s) ≤ 2 * L) (hh : 1 ≤ S + s) :
    ((D + 1 : ℕ) : ℝ) ≤ (d : ℝ) * Real.sqrt (2 * ((L : ℝ) / ((S : ℝ) + s))) := by
  have e1 : D + 1 ≤ r * d := by
    rw [hD]
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.succ_mul]; omega
  have hnat : (D + 1) ^ 2 * (S + s) ≤ 2 * d ^ 2 * L := by
    calc (D + 1) ^ 2 * (S + s) ≤ (r * d) ^ 2 * (S + s) := by gcongr
      _ = d ^ 2 * (r ^ 2 * (S + s)) := by ring
      _ ≤ d ^ 2 * (2 * L) := Nat.mul_le_mul_left _ hr2h
      _ = 2 * d ^ 2 * L := by ring
  have hh' : (0:ℝ) < (S : ℝ) + s := by exact_mod_cast hh
  have key : (((D + 1 : ℕ) : ℝ)) ^ 2 ≤ (d : ℝ) ^ 2 * (2 * ((L : ℝ) / ((S : ℝ) + s))) := by
    rw [show (d : ℝ) ^ 2 * (2 * ((L : ℝ) / ((S : ℝ) + s))) = (2 * (d:ℝ) ^ 2 * L) / ((S:ℝ) + s) by
      ring, le_div_iff₀ hh']
    exact_mod_cast hnat
  calc (((D + 1 : ℕ) : ℝ)) ≤ Real.sqrt ((d : ℝ) ^ 2 * (2 * ((L : ℝ) / ((S : ℝ) + s)))) :=
        a1_sqrt_le _ _ (by positivity) (by positivity) key
    _ = (d : ℝ) * Real.sqrt (2 * ((L : ℝ) / ((S : ℝ) + s))) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
theorem a1_real_z (L' S' S s L : ℕ) (hfin : L' ^ 2 * (S + s) ≤ 256 * L * (S' + s) ^ 2)
    (hs : 1 ≤ s) :
    (L' : ℝ) / ((S' : ℝ) + s) ≤ 16 * Real.sqrt ((L : ℝ) / ((S : ℝ) + s)) := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hh : (0:ℝ) < (S : ℝ) + s := by positivity
  have hh' : (0:ℝ) < (S' : ℝ) + s := by positivity
  have key : ((L' : ℝ) / ((S' : ℝ) + s)) ^ 2 ≤ 256 * ((L : ℝ) / ((S : ℝ) + s)) := by
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) hh]
    exact_mod_cast hfin
  calc (L' : ℝ) / ((S' : ℝ) + s) ≤ Real.sqrt (256 * ((L : ℝ) / ((S : ℝ) + s))) :=
        a1_sqrt_le _ _ (by positivity) (by positivity) key
    _ = 16 * Real.sqrt ((L : ℝ) / ((S : ℝ) + s)) := by
        rw [Real.sqrt_mul (by norm_num), show (256:ℝ) = 16 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
set_option maxHeartbeats 1000000 in
theorem phase1_step (d B : ℕ) (hd : 2 ^ 19 ≤ d) (hB : 1024 * Nat.size d < Nat.size B) :
    nextB0 d B < B ∧ Dg0 d B < B ∧ 1 ≤ Dg0 d B ∧
    ((Dg0 d B + 1 : ℕ) : ℝ) ≤ (d : ℝ) * Real.sqrt (2 * zM d B) ∧
    zM d (nextB0 d B) ≤ 16 * Real.sqrt (zM d B) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.size d := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = Nat.size B := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S, S = Nat.size L := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H, H = Nat.size (S + s) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = (S - H) / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 2 ^ j := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (L + r - 1) / r := ⟨_, rfl⟩
  have hjdef : jOf d B = j := by simp only [jOf, ← hs, ← hLdef, ← hSdef, ← hHdef, hj]
  have hmdef : mOf d B = m := by simp only [mOf, hjdef, ← hLdef, ← hr, hm]
  have hplan : plan0 d B = (2 ^ m, r) := by
    rw [plan0, if_pos hB, hmdef, hjdef, hr]
  have hDg : Dg0 d B = (r - 1) * d := by rw [Dg0, hplan]
  have hnext : nextB0 d B = (2 ^ m - 1) * (∑ i ∈ Finset.range (r - 1), ((r - 1) * d) ^ i) +
      B / (2 ^ m) ^ (r - 1) * ((r - 1) * d) ^ (r - 1) := by
    rw [nextB0, hDg, hplan]
  have hzB : zM d B = (L : ℝ) / ((S : ℝ) + s) := by
    simp only [zM, ← hs, ← hLdef, ← hSdef]
  rw [hDg, hnext, hzB]
  rw [← hLdef] at hB; rw [← hs] at hB
  obtain ⟨D, hDdef⟩ : ∃ D, D = (r - 1) * d := ⟨_, rfl⟩
  rw [← hDdef]
  obtain ⟨B', hB'def⟩ : ∃ B', B' = (2 ^ m - 1) * (∑ i ∈ Finset.range (r - 1), D ^ i) +
      B / (2 ^ m) ^ (r - 1) * D ^ (r - 1) := ⟨_, rfl⟩
  rw [← hB'def]
  have hs20 : 20 ≤ s := by
    rw [hs]; exact Nat.lt_size.2 (le_trans (by norm_num) hd)
  have hdlt : d < 2 ^ s := by rw [hs]; exact Nat.lt_size_self d
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hBpow : 2 ^ (L - 1) ≤ B := Nat.lt_size.1 (by omega)
  have hBlt2 : B < 2 ^ L := by rw [hLdef]; exact Nat.lt_size_self B
  have hLlow : 2 ^ (S - 1) ≤ L := Nat.lt_size.1 (by
    have : 0 < S := by rw [hSdef]; exact Nat.size_pos.2 (by omega)
    omega)
  have hLlt : L < 2 ^ S := by rw [hSdef]; exact Nat.lt_size_self L
  have hS15 : 15 ≤ S := by
    rw [hSdef]; exact Nat.lt_size.2 (by
      have : (2:ℕ) ^ 14 = 16384 := by norm_num
      omega)
  have h32S : 32 * S ≤ L := by
    have h1 := a1_lin_pow S (by omega)
    have h2 : 2 ^ S = 2 * 2 ^ (S - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have h16 : 16 * (S + s) < L := by omega
  have hH1 : 1 ≤ H := by rw [hHdef]; exact Nat.size_pos.2 (by omega)
  have hHlow : 2 ^ (H - 1) ≤ S + s := Nat.lt_size.1 (by rw [← hHdef]; omega)
  have hHlt : S + s < 2 ^ H := by rw [hHdef]; exact Nat.lt_size_self _
  have hHS : H + 4 ≤ S := by
    have h1 : 2 ^ (H + 3) ≤ 16 * (S + s) := by
      have : 2 ^ (H + 3) = 16 * 2 ^ (H - 1) := by
        rw [show (16:ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
      omega
    have : 2 ^ (H + 3) < 2 ^ S := by omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
    omega
  have hj2 : 2 ≤ j := by omega
  have hjS : j ≤ S := by omega
  have hr4 : 4 ≤ r := by
    rw [hr]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj2
  have hr1 : 1 ≤ r := by omega
  have hrsq : r ^ 2 = 2 ^ (2 * j) := by rw [hr, ← pow_mul, mul_comm]
  have hr2h : r ^ 2 * (S + s) ≤ 2 * L := by
    have h1 : 2 ^ (2 * j) ≤ 2 ^ (S - H) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (S - H) * 2 ^ H = 2 ^ S := by rw [← pow_add]; congr 1; omega
    have h4 : 2 ^ S = 2 * 2 ^ (S - 1) := by rw [← pow_succ']; congr 1; omega
    rw [hrsq]
    calc 2 ^ (2 * j) * (S + s) ≤ 2 ^ (S - H) * (S + s) := Nat.mul_le_mul_right _ h1
      _ ≤ 2 ^ (S - H) * 2 ^ H := Nat.mul_le_mul_left _ hHlt.le
      _ ≤ 2 * L := by omega
  have hr2l : L < 4 * r ^ 2 * (S + s) := by
    have h1 : 2 ^ (S - H - 1) ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ S = 2 ^ 2 * 2 ^ (S - H - 1) * 2 ^ (H - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hrsq]
    calc L < 2 ^ S := hLlt
      _ = 4 * 2 ^ (S - H - 1) * 2 ^ (H - 1) := by rw [h3]; norm_num
      _ ≤ 4 * 2 ^ (2 * j) * (S + s) := by gcongr
  have hmr1 : L ≤ m * r := by
    have h1 := Nat.lt_div_mul_add (a := L + r - 1) (show 0 < r by omega)
    rw [← hm] at h1
    generalize m * r = X at *
    omega
  have hmr2 : m * r ≤ L + r - 1 := by
    have h1 := Nat.div_mul_le_self (L + r - 1) r
    rw [← hm] at h1; exact h1
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hmr1; omega
    · exact h
  have hBβ : B < (2 ^ m) ^ r := by
    rw [← pow_mul]; exact lt_of_lt_of_le hBlt2 (Nat.pow_le_pow_right (by norm_num) hmr1)
  have hD1 : 1 ≤ D := by rw [hDdef]; exact Nat.mul_pos (by omega) (by omega)
  have hDlt : D < 2 ^ (j + s) := by
    rw [hDdef, pow_add, ← hr]
    calc (r - 1) * d < r * d := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ r * 2 ^ s := Nat.mul_le_mul_left _ hdlt.le
  have hB'up : B' < 2 ^ (m + (S + s) * r) := by
    have h1 := a1_formula_upper (2 ^ m) r D B hr1 hD1 hBβ
    rw [← hB'def] at h1
    have h2 : (2 ^ m - 1) * r * D ^ (r - 1) < 2 ^ m * r * D ^ (r - 1) := by
      have : 0 < r * D ^ (r - 1) := by positivity
      have h0 : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt (by positivity) (by norm_num)
      calc (2 ^ m - 1) * r * D ^ (r - 1) = (2 ^ m - 1) * (r * D ^ (r - 1)) := by ring
        _ < 2 ^ m * (r * D ^ (r - 1)) := Nat.mul_lt_mul_of_pos_right h0 this
        _ = _ := by ring
    have h3 : 2 ^ m * r * D ^ (r - 1) ≤ 2 ^ m * 2 ^ j * (2 ^ (j + s)) ^ (r - 1) := by
      rw [hr]; gcongr
    have h4 : 2 ^ m * 2 ^ j * (2 ^ (j + s)) ^ (r - 1) ≤ 2 ^ (m + (S + s) * r) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by norm_num)
      have : j + (j + s) * (r - 1) ≤ (S + s) * r := by
        have e1 : j + (j + s) * (r - 1) ≤ (j + s) * r := by
          obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; nlinarith
        exact le_trans e1 (Nat.mul_le_mul_right _ (by omega))
      omega
    omega
  have hL'up : Nat.size B' ≤ m + (S + s) * r := Nat.size_le.2 hB'up
  have hB'low : 2 ^ (m - 1) ≤ B' := by
    have h1 := a1_formula_lower (2 ^ m) r D B (by omega)
    rw [← hB'def] at h1
    have : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hL'low : m ≤ Nat.size B' := by
    have := Nat.lt_size.2 hB'low; omega
  obtain ⟨L', hL'def⟩ : ∃ L', L' = Nat.size B' := ⟨_, rfl⟩
  rw [← hL'def] at hL'up hL'low
  have hA : L' ^ 2 ≤ 16 * L * (S + s) :=
    a1_A L (S + s) r m L' hr1 hr2h hr2l (by omega) (by omega) hmr2 hL'up
  have hL'1 : 1 ≤ L' := by omega
  have hB2 : S + s ≤ 4 * (Nat.size L' + s) := by
    have h1 : L ≤ 2 * L' ^ 2 := a1_B L L' m r (S + s) hmr1 hr2h (by omega) hL'low
    have h2 : L' < 2 ^ Nat.size L' := Nat.lt_size_self L'
    have h3 : 2 * L' ^ 2 < 2 ^ (2 * Nat.size L' + 1) := by
      rw [show 2 ^ (2 * Nat.size L' + 1) = (2 ^ Nat.size L') ^ 2 * 2 by rw [pow_succ, pow_mul']]
      have : L' ^ 2 < (2 ^ Nat.size L') ^ 2 := Nat.pow_lt_pow_left h2 (by norm_num)
      linarith
    have h4 : 2 ^ (S - 1) < 2 ^ (2 * Nat.size L' + 1) := by omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h4
    omega
  have hfin : L' ^ 2 * (S + s) ≤ 256 * L * (Nat.size L' + s) ^ 2 := by
    calc L' ^ 2 * (S + s) ≤ 16 * L * (S + s) * (S + s) := Nat.mul_le_mul_right _ hA
      _ = 16 * L * (S + s) ^ 2 := by ring
      _ ≤ 16 * L * (4 * (Nat.size L' + s)) ^ 2 := by gcongr
      _ = 256 * L * (Nat.size L' + s) ^ 2 := by ring
  have hL'L : L' < L := by
    have e : 16 * L * (S + s) < L * L := by
      rw [show 16 * L * (S + s) = L * (16 * (S + s)) by ring]
      exact Nat.mul_lt_mul_of_pos_left h16 (by omega)
    have : L' ^ 2 < L ^ 2 := by rw [sq L]; exact lt_of_le_of_lt hA e
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : B' < 2 ^ L' := by rw [hL'def]; exact Nat.lt_size_self B'
    have : 2 ^ L' ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have : 2 ^ (j + s) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · exact hD1
  · exact a1_real_D D d r L S s hDdef hr1 hd1 hr2h (by omega)
  · have hzB' : zM d B' = (L' : ℝ) / ((Nat.size L' : ℝ) + s) := by
      simp only [zM, ← hs, ← hL'def]
    rw [hzB']
    exact a1_real_z L' (Nat.size L') S s L hfin (by omega)
end PEDS
namespace PEDS
theorem a2_plan (d B : ℕ) (hB : ¬ 1024 * Nat.size d < Nat.size B) :
    plan0 d B = (Nat.sqrt (d * B) + 1, 2) := by
  unfold plan0; rw [if_neg hB]
theorem a2_next (d B : ℕ) (hB : ¬ 1024 * Nat.size d < Nat.size B) :
    nextB0 d B = Nat.sqrt (d * B) + B / (Nat.sqrt (d * B) + 1) * d := by
  have hD : Dg0 d B = d := by unfold Dg0; rw [a2_plan d B hB]; simp
  unfold nextB0; rw [hD, a2_plan d B hB]; simp
theorem phase2_step (d B : ℕ) (hd : 1 ≤ d) (hB : ¬ 1024 * Nat.size d < Nat.size B) (h4 : 4 * d < B) :
    Dg0 d B = d ∧ ((nextB0 d B : ℕ) : ℝ) < 2 * Real.sqrt ((d : ℝ) * B) ∧ nextB0 d B < B := by
  have hD : Dg0 d B = d := by unfold Dg0; rw [a2_plan d B hB]; simp
  set s := Nat.sqrt (d * B) with hs
  have hs1 : s * s ≤ d * B := Nat.sqrt_le (d * B)
  have hs2 : d * B < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (d * B)
  have hpos : (0 : ℝ) < (d : ℝ) * B := by
    have : (0:ℝ) < d := by exact_mod_cast hd
    have : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    positivity
  set R := Real.sqrt ((d : ℝ) * B) with hR
  have hR0 : 0 < R := Real.sqrt_pos.mpr hpos
  have hRsq : R * R = (d : ℝ) * B := Real.mul_self_sqrt hpos.le
  have hsR : (s : ℝ) ≤ R := by
    rw [hR]; apply Real.le_sqrt_of_sq_le
    have : ((s * s : ℕ) : ℝ) ≤ ((d * B : ℕ) : ℝ) := by exact_mod_cast hs1
    push_cast at this; nlinarith
  have hRs : R < (s : ℝ) + 1 := by
    have h2 : ((d * B : ℕ) : ℝ) < (((s + 1) * (s + 1) : ℕ) : ℝ) := by exact_mod_cast hs2
    push_cast at h2
    nlinarith
  have hdiv : ((B / (s + 1) * d : ℕ) : ℝ) < R := by
    have h1 : ((B / (s + 1) : ℕ) : ℝ) * ((s : ℝ) + 1) ≤ (B : ℝ) := by
      have : B / (s + 1) * (s + 1) ≤ B := Nat.div_mul_le_self B (s + 1)
      exact_mod_cast this
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    push_cast
    have key : ((B / (s + 1) : ℕ) : ℝ) * d * ((s : ℝ) + 1) < R * ((s : ℝ) + 1) := by
      calc ((B / (s + 1) : ℕ) : ℝ) * d * ((s : ℝ) + 1)
          = d * (((B / (s + 1) : ℕ) : ℝ) * ((s : ℝ) + 1)) := by ring
        _ ≤ d * B := by exact mul_le_mul_of_nonneg_left h1 hd0.le
        _ = R * R := hRsq.symm
        _ < R * ((s : ℝ) + 1) := by exact mul_lt_mul_of_pos_left hRs hR0
    have hs0 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    exact lt_of_mul_lt_mul_right key hs0.le
  have hnext : ((nextB0 d B : ℕ) : ℝ) < 2 * R := by
    rw [a2_next d B hB]
    have : ((s + B / (s + 1) * d : ℕ) : ℝ) = (s : ℝ) + ((B / (s + 1) * d : ℕ) : ℝ) := by push_cast; ring
    rw [this]; linarith
  refine ⟨hD, hnext, ?_⟩
  have h2R : 2 * R ≤ (B : ℝ) := by
    have hB0 : (0 : ℝ) ≤ B := by positivity
    have h4' : (4 : ℝ) * d < B := by exact_mod_cast h4
    have : (2 * R) * (2 * R) ≤ (B : ℝ) * B := by nlinarith
    nlinarith
  exact_mod_cast (lt_of_lt_of_le hnext h2R)
end PEDS
namespace PEDS
open Real
theorem a3_size_ge {d : ℕ} (hd : 2 ^ 64 ≤ d) : 65 ≤ Nat.size d := by
  rw [Nat.succ_le_iff, Nat.lt_size]; exact hd
theorem a3_pow_lin : ∀ k, 15 ≤ k → 1024 * k ≤ 2 ^ (k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]; ring
    rw [this]; omega
theorem a3_size_small (L : ℕ) (hL : 2 ^ 14 ≤ L) : 1024 * Nat.size L ≤ L := by
  have h1 : 15 ≤ Nat.size L := by rw [Nat.succ_le_iff, Nat.lt_size]; exact hL
  have h2 : 2 ^ (Nat.size L - 1) ≤ L := Nat.lt_size.1 (by omega)
  have := a3_pow_lin _ h1; omega
theorem a3_z_big {d B : ℕ} (hd : 2 ^ 64 ≤ d) (hB : 1024 * Nat.size d < Nat.size B) :
    512 < zM d B := by
  have hs := a3_size_ge hd
  have hL : 2 ^ 14 ≤ Nat.size B := by
    have : 2 ^ 14 ≤ 1024 * 65 := by norm_num
    omega
  have h1 := a3_size_small _ hL
  have hspos : (0:ℝ) < Nat.size d := by exact_mod_cast (by omega : 0 < Nat.size d)
  unfold zM
  rw [lt_div_iff₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hspos)]
  have : 512 * (Nat.size (Nat.size B) + Nat.size d) < Nat.size B := by omega
  exact_mod_cast this
theorem a3_zM_le {d B : ℕ} (hd : 1 ≤ Nat.size d) : zM d B ≤ Nat.size B := by
  unfold zM
  have hspos : (1:ℝ) ≤ (Nat.size (Nat.size B) : ℝ) + Nat.size d := by
    have : (1:ℝ) ≤ Nat.size d := by exact_mod_cast hd
    have : (0:ℝ) ≤ Nat.size (Nat.size B) := Nat.cast_nonneg _
    linarith
  rw [div_le_iff₀ (by linarith)]
  have : (0:ℝ) ≤ Nat.size B := Nat.cast_nonneg _
  nlinarith
theorem a3_P1_gt {d t B : ℕ} (hd : 2 ^ 64 ≤ d) (ht6 : t ≤ 6 * d)
    (hP : 1024 * Nat.size d < Nat.size B) : t < B := by
  have hs := a3_size_ge hd
  have h1 : 2 ^ (Nat.size d + 3) ≤ B := by
    apply Nat.lt_size.1; omega
  have h2 : d < 2 ^ Nat.size d := Nat.lt_size_self d
  have : 2 ^ (Nat.size d + 3) = 8 * 2 ^ Nat.size d := by rw [pow_add]; ring
  omega
theorem a3_active_iff {d t B : ℕ} (hd : 2 ^ 64 ≤ d) (ht4 : 4 * d ≤ t) (ht6 : t ≤ 6 * d) :
    active0 d t B ↔ t < B := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have hd19 : 2 ^ 19 ≤ d := le_trans (by norm_num) hd
    have hd1 : 1 ≤ d := le_trans (by norm_num) hd
    by_cases hP : 1024 * Nat.size d < Nat.size B
    · exact (phase1_step d B hd19 hP).1
    · exact (phase2_step d B hd1 hP (by omega)).2.2
theorem a3_bseq_succ_le (d t B0 i : ℕ) : bseq d t B0 (i + 1) ≤ bseq d t B0 i := by
  simp only [bseq]; split_ifs with h
  · exact h.2.le
  · exact le_rfl
theorem a3_bseq_le (d t B0 : ℕ) : ∀ i, bseq d t B0 i ≤ B0 := by
  intro i
  induction i with
  | zero => simp [bseq]
  | succ i ih => exact le_trans (a3_bseq_succ_le d t B0 i) ih
theorem a3_prod_pot (d t B0 : ℕ) (Φ : ℕ → ℝ) (hact : ∀ B, active0 d t B ↔ t < B)
    (hstep : ∀ B, t < B → ((Dg0 d B + 1 : ℕ) : ℝ) * Φ (nextB0 d B) ≤ Φ B) :
    ∀ i, (nprod d t B0 i : ℝ) * Φ (bseq d t B0 i) ≤ Φ B0 := by
  intro i
  induction i with
  | zero => simp [nprod, bseq]
  | succ i ih =>
    simp only [nprod, bseq]
    by_cases h : active0 d t (bseq d t B0 i)
    · rw [if_pos h, if_pos h]
      have := hstep _ ((hact _).1 h)
      calc ((nprod d t B0 i * (Dg0 d (bseq d t B0 i) + 1) : ℕ) : ℝ) * Φ (nextB0 d (bseq d t B0 i))
          = (nprod d t B0 i : ℝ) * (((Dg0 d (bseq d t B0 i) + 1 : ℕ) : ℝ) *
              Φ (nextB0 d (bseq d t B0 i))) := by push_cast; ring
        _ ≤ (nprod d t B0 i : ℝ) * Φ (bseq d t B0 i) :=
            mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        _ ≤ _ := ih
    · rw [if_neg h, if_neg h]; simpa using ih
theorem a3_count_pot (d t B0 : ℕ) (Γ : ℕ → ℝ) (hact : ∀ B, active0 d t B ↔ t < B)
    (hstep : ∀ B, t < B → t < nextB0 d B → Γ (nextB0 d B) ≤ Γ B - 1) :
    ∀ i : ℕ, bseq d t B0 i ≤ t ∨ Γ (bseq d t B0 i) ≤ Γ B0 - i := by
  intro i
  induction i with
  | zero => right; simp [bseq]
  | succ i ih =>
    by_cases h : t < bseq d t B0 i
    · have ha := (hact _).2 h
      have he : bseq d t B0 (i + 1) = nextB0 d (bseq d t B0 i) := by
        simp only [bseq]; rw [if_pos ha]
      rw [he]
      rcases ih with ih | ih
      · omega
      · by_cases h2 : t < nextB0 d (bseq d t B0 i)
        · right; have := hstep _ h h2; push_cast; linarith
        · left; omega
    · left
      have : bseq d t B0 (i + 1) ≤ bseq d t B0 i := a3_bseq_succ_le d t B0 i
      omega
theorem a3_logb_step {x x' η : ℝ} (hη : 0 < η) (hx : 0 < x) (hx'0 : 0 < x')
    (hx' : η ≤ Real.log x') (hle : x' ≤ Real.sqrt x) :
    Real.logb 2 (Real.log x' / η) + 1 ≤ Real.logb 2 (Real.log x / η) := by
  have h1 : Real.log x' ≤ Real.log x / 2 := by
    rw [← Real.log_sqrt hx.le]; exact Real.log_le_log hx'0 hle
  have hA : 0 < Real.log x' / η := div_pos (lt_of_lt_of_le hη hx') hη
  have h2 : Real.log x' / η ≤ (Real.log x / η) / 2 := by
    calc Real.log x' / η ≤ (Real.log x / 2) / η := div_le_div_of_nonneg_right h1 hη.le
      _ = (Real.log x / η) / 2 := by ring
  have hpos : 0 < Real.log x / η := by linarith
  have h3 := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hA h2
  rw [Real.logb_div hpos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)] at h3
  linarith
theorem a3_loglog_step {w w' : ℝ} (hw' : 2 < w') (hle : w' ≤ Real.sqrt w) :
    Real.logb 2 (Real.logb 2 w') + 1 ≤ Real.logb 2 (Real.logb 2 w) := by
  have hw : 0 < w := by
    by_contra h; push Not at h
    rw [Real.sqrt_eq_zero'.2 h] at hle; linarith
  have h1 : Real.logb 2 w' ≤ Real.logb 2 w / 2 := by
    have : Real.logb 2 (Real.sqrt w) = Real.logb 2 w / 2 := by
      unfold Real.logb; rw [Real.log_sqrt hw.le]; ring
    rw [← this]; exact Real.logb_le_logb_of_le (by norm_num) (by linarith) hle
  have hA : 1 < Real.logb 2 w' := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) hw'
  have hpos : 0 < Real.logb 2 w := by linarith
  have h3 := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by linarith) h1
  rw [Real.logb_div hpos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)] at h3
  linarith
def a3_P1 (d B : ℕ) : Prop := 1024 * Nat.size d < Nat.size B
noncomputable def a3_w (d B : ℕ) : ℝ := zM d B / 256
noncomputable def a3_x (d B : ℕ) : ℝ := (B : ℝ) / (4 * d)
noncomputable def a3_g (η : ℝ) (d B : ℕ) : ℝ := Real.logb 2 (Real.log (a3_x d B) / η)
noncomputable def a3_a (d B : ℕ) : ℝ := Real.logb 2 (Real.logb 2 (a3_w d B))
instance (d B : ℕ) : Decidable (a3_P1 d B) := by unfold a3_P1; infer_instance
theorem a3_w_big {d B : ℕ} (hd : 2 ^ 64 ≤ d) (hP : a3_P1 d B) : 2 < a3_w d B := by
  have := a3_z_big hd hP; unfold a3_w; linarith
theorem a3_a_pos {d B : ℕ} (hd : 2 ^ 64 ≤ d) (hP : a3_P1 d B) : 0 < a3_a d B := by
  have hw := a3_w_big hd hP
  unfold a3_a
  have hA : 1 < Real.logb 2 (a3_w d B) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) hw
  exact Real.logb_pos (by norm_num) hA
theorem a3_ph1 {d B : ℕ} (hd : 2 ^ 64 ≤ d) (hP : a3_P1 d B) :
    nextB0 d B < B ∧ ((Dg0 d B + 1 : ℕ) : ℝ) ≤ 23 * d * Real.sqrt (a3_w d B) ∧
    (a3_P1 d (nextB0 d B) → a3_w d (nextB0 d B) ≤ Real.sqrt (a3_w d B)) := by
  have hd19 : 2 ^ 19 ≤ d := le_trans (by norm_num) hd
  obtain ⟨h1, -, -, h4, h5⟩ := phase1_step d B hd19 hP
  have hz := a3_z_big hd hP
  refine ⟨h1, ?_, fun _ => ?_⟩
  · refine le_trans h4 ?_
    have : Real.sqrt (2 * zM d B) ≤ 23 * Real.sqrt (a3_w d B) := by
      have e : 23 * Real.sqrt (a3_w d B) = Real.sqrt (529 * a3_w d B) := by
        rw [Real.sqrt_mul (by norm_num)]
        congr 1
        rw [show (529:ℝ) = 23 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [e]; apply Real.sqrt_le_sqrt; unfold a3_w; linarith
    have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg _
    nlinarith
  · unfold a3_w
    have e : Real.sqrt (zM d B / 256) = Real.sqrt (zM d B) / 16 := by
      rw [Real.sqrt_div' _ (by norm_num), show (256:ℝ) = 16 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [e]; linarith
theorem a3_ph2 {d t B : ℕ} (hd : 2 ^ 64 ≤ d) (ht4 : 4 * d ≤ t) (hP : ¬ a3_P1 d B) (htB : t < B) :
    Dg0 d B = d ∧ nextB0 d B < B ∧ ¬ a3_P1 d (nextB0 d B) ∧ 0 < a3_x d B ∧
    0 ≤ a3_x d (nextB0 d B) ∧ a3_x d (nextB0 d B) ≤ Real.sqrt (a3_x d B) := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  obtain ⟨h1, h2, h3⟩ := phase2_step d B hd1 hP (by omega)
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd1
  have hBpos : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  refine ⟨h1, h3, ?_, ?_, ?_, ?_⟩
  · unfold a3_P1 at *
    have := Nat.size_le_size h3.le; omega
  · unfold a3_x; positivity
  · unfold a3_x; positivity
  · unfold a3_x
    rw [Real.le_sqrt (by positivity)]
    have hB' : (0:ℝ) ≤ nextB0 d B := Nat.cast_nonneg _
    have hsq : ((nextB0 d B : ℕ) : ℝ) ^ 2 ≤ 4 * d * B := by
      have hs : Real.sqrt ((d:ℝ) * B) ^ 2 = d * B := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg ((d:ℝ) * B)]
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    · nlinarith
    · positivity
theorem a3_logx_le {d B : ℕ} (hd : 1 ≤ d) (hP : ¬ a3_P1 d B) (hB : 1 ≤ B) :
    Real.log (a3_x d B) ≤ 1024 * Nat.size d := by
  have hdpos : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hBpos : (0:ℝ) < B := by exact_mod_cast hB
  have h1 : Real.log (a3_x d B) ≤ Real.log B := by
    unfold a3_x
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2 : B < 2 ^ (1024 * Nat.size d) := by
    unfold a3_P1 at hP
    exact lt_of_lt_of_le (Nat.lt_size_self B) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3 : Real.log B ≤ 1024 * Nat.size d * Real.log 2 := by
    have : (B:ℝ) ≤ 2 ^ (1024 * Nat.size d) := by exact_mod_cast h2.le
    calc Real.log B ≤ Real.log ((2:ℝ) ^ (1024 * Nat.size d)) := Real.log_le_log hBpos this
      _ = _ := by rw [Real.log_pow]; push_cast; ring
  have hl2 := Real.log_two_lt_d9
  have : (0:ℝ) ≤ Nat.size d := Nat.cast_nonneg _
  nlinarith
theorem a3_g_nonneg {η : ℝ} {d B : ℕ} (hη : 0 < η) (h : η ≤ Real.log (a3_x d B)) :
    0 ≤ a3_g η d B := by
  unfold a3_g
  exact Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hη]; linarith)
theorem a3_x_pos_of {η : ℝ} {d B : ℕ} (hη : 0 < η) (h : η ≤ Real.log (a3_x d B)) :
    0 < a3_x d B := by
  have h0 : 0 ≤ a3_x d B := by unfold a3_x; positivity
  rcases h0.lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1, Real.log_zero] at h; linarith
theorem a3_gamma (d t B0 : ℕ) (hd : 2 ^ 64 ≤ d) (ht4 : 4 * d ≤ t) (ht6 : t ≤ 6 * d) (η G : ℝ)
    (hη : 0 < η) (hηB : ∀ B, t < B → η ≤ Real.log (a3_x d B))
    (hG : ∀ B, t < B → ¬ a3_P1 d B → a3_g η d B ≤ G) (hG0 : 0 ≤ G) (F : ℕ)
    (hF : (if a3_P1 d B0 then a3_a d B0 + G + 1 else a3_g η d B0) < F) :
    bseq d t B0 F ≤ t := by
  set Γ : ℕ → ℝ := fun B => if a3_P1 d B then a3_a d B + G + 1 else a3_g η d B with hΓ
  have hact : ∀ B, active0 d t B ↔ t < B := fun B => a3_active_iff hd ht4 ht6
  have hstep : ∀ B, t < B → t < nextB0 d B → Γ (nextB0 d B) ≤ Γ B - 1 := by
    intro B hB hB'
    by_cases hP : a3_P1 d B
    · obtain ⟨-, -, h3⟩ := a3_ph1 hd hP
      have ha := a3_a_pos hd hP
      simp only [hΓ, if_pos hP]
      by_cases hP' : a3_P1 d (nextB0 d B)
      · rw [if_pos hP']
        have := a3_loglog_step (a3_w_big hd hP') (h3 hP')
        unfold a3_a; linarith
      · rw [if_neg hP']; have := hG _ hB' hP'; linarith
    · obtain ⟨-, -, hP', hx, -, hle⟩ := a3_ph2 hd ht4 hP hB
      simp only [hΓ, if_neg hP, if_neg hP']
      have hη' := hηB _ hB'
      have := a3_logb_step hη hx (a3_x_pos_of hη hη') hη' hle
      unfold a3_g; linarith
  have hnn : ∀ B, t < B → 0 ≤ Γ B := by
    intro B hB
    simp only [hΓ]
    split_ifs with hP
    · have := a3_a_pos hd hP; linarith
    · exact a3_g_nonneg hη (hηB B hB)
  rcases a3_count_pot d t B0 Γ hact hstep F with h | h
  · exact h
  · by_contra hc; push Not at hc
    have := hnn _ hc
    have : Γ B0 < F := hF
    linarith
theorem a3_sqrt_le_self {w : ℝ} (hw : 1 ≤ w) : Real.sqrt w ≤ w := by
  have h1 : 1 ≤ Real.sqrt w := by rw [Real.one_le_sqrt]; exact hw
  have h2 := Real.mul_self_sqrt (show 0 ≤ w by linarith)
  nlinarith
noncomputable def a3_Φ (d t : ℕ) (η Gε : ℝ) (B : ℕ) : ℝ :=
  if B ≤ t then 1 else if a3_P1 d B then
    ((23:ℝ) * d) ^ (a3_a d B + 1) * a3_w d B * ((d:ℝ) + 1) ^ Gε
  else ((d:ℝ) + 1) ^ (a3_g η d B + 2)
theorem a3_phi (d t B0 : ℕ) (hd : 2 ^ 64 ≤ d) (ht4 : 4 * d ≤ t) (ht6 : t ≤ 6 * d) (η Gε : ℝ)
    (hη : 0 < η) (hηB : ∀ B, t < B → η ≤ Real.log (a3_x d B))
    (hG : ∀ B, t < B → ¬ a3_P1 d B → a3_g η d B + 2 ≤ Gε) (hGε0 : 0 ≤ Gε) (F : ℕ) :
    (nprod d t B0 F : ℝ) * a3_Φ d t η Gε (bseq d t B0 F) ≤ a3_Φ d t η Gε B0 := by
  have hact : ∀ B, active0 d t B ↔ t < B := fun B => a3_active_iff hd ht4 ht6
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (le_trans (by norm_num) hd : 1 ≤ d)
  have hb23 : (1:ℝ) ≤ 23 * d := by linarith
  have hb1 : (1:ℝ) ≤ d + 1 := by linarith
  have hM : 1 ≤ ((d:ℝ) + 1) ^ Gε := Real.one_le_rpow hb1 hGε0
  apply a3_prod_pot d t B0 _ hact
  intro B hB
  have hΦB : ¬ B ≤ t := by omega
  by_cases hP : a3_P1 d B
  · obtain ⟨-, hc, h3⟩ := a3_ph1 hd hP
    have hw := a3_w_big hd hP
    have ha := a3_a_pos hd hP
    have hsw : 0 ≤ Real.sqrt (a3_w d B) := Real.sqrt_nonneg _
    have hswle : Real.sqrt (a3_w d B) ≤ a3_w d B := a3_sqrt_le_self (by linarith)
    have hra : ((23:ℝ) * d) ^ (a3_a d B + 1) = ((23:ℝ) * d) ^ (a3_a d B) * (23 * d) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]
    have hra1 : 1 ≤ ((23:ℝ) * d) ^ (a3_a d B) := Real.one_le_rpow hb23 ha.le
    have hcost0 : (0:ℝ) ≤ ((Dg0 d B + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hT : 23 * d * Real.sqrt (a3_w d B) * ((d:ℝ) + 1) ^ Gε ≤
        ((23:ℝ) * d) ^ (a3_a d B + 1) * a3_w d B * ((d:ℝ) + 1) ^ Gε := by
      rw [hra]
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      have : 23 * (d:ℝ) * Real.sqrt (a3_w d B) ≤ ((23:ℝ) * d) * a3_w d B :=
        mul_le_mul_of_nonneg_left hswle (by linarith)
      nlinarith
    simp only [a3_Φ, if_neg hΦB, if_pos hP]
    by_cases hB' : nextB0 d B ≤ t
    · rw [if_pos hB', mul_one]
      calc ((Dg0 d B + 1 : ℕ) : ℝ) ≤ 23 * d * Real.sqrt (a3_w d B) := hc
        _ ≤ 23 * d * Real.sqrt (a3_w d B) * ((d:ℝ) + 1) ^ Gε := by
            have : 0 ≤ 23 * (d:ℝ) * Real.sqrt (a3_w d B) := by positivity
            nlinarith
        _ ≤ _ := hT
    · rw [if_neg hB']
      by_cases hP' : a3_P1 d (nextB0 d B)
      · rw [if_pos hP']
        have hw' := a3_w_big hd hP'
        have hle := h3 hP'
        have hstep := a3_loglog_step hw' hle
        have hra' : ((23:ℝ) * d) ^ (a3_a d (nextB0 d B) + 1) ≤ ((23:ℝ) * d) ^ (a3_a d B) :=
          Real.rpow_le_rpow_of_exponent_le hb23 (by unfold a3_a; linarith)
        have hpos' : 0 ≤ ((23:ℝ) * d) ^ (a3_a d (nextB0 d B) + 1) := by positivity
        have hss := Real.mul_self_sqrt (show 0 ≤ a3_w d B by linarith)
        set R := ((23:ℝ) * d) ^ (a3_a d B)
        set R' := ((23:ℝ) * d) ^ (a3_a d (nextB0 d B) + 1)
        set M := ((d:ℝ) + 1) ^ Gε
        set S := Real.sqrt (a3_w d B)
        rw [hra]
        calc ((Dg0 d B + 1 : ℕ) : ℝ) * (R' * a3_w d (nextB0 d B) * M)
            ≤ (23 * d * S) * (R * S * M) := by
              apply mul_le_mul hc _ (by positivity) (by positivity)
              apply mul_le_mul_of_nonneg_right _ (by linarith)
              exact mul_le_mul hra' hle (by linarith) (by positivity)
          _ = R * (23 * d) * (S * S) * M := by ring
          _ = _ := by rw [hss]
      · rw [if_neg hP']
        have hg := hG _ (by omega) hP'
        have h1 : ((d:ℝ) + 1) ^ (a3_g η d (nextB0 d B) + 2) ≤ ((d:ℝ) + 1) ^ Gε :=
          Real.rpow_le_rpow_of_exponent_le hb1 hg
        calc ((Dg0 d B + 1 : ℕ) : ℝ) * ((d:ℝ) + 1) ^ (a3_g η d (nextB0 d B) + 2)
            ≤ (23 * d * Real.sqrt (a3_w d B)) * ((d:ℝ) + 1) ^ Gε :=
              mul_le_mul hc h1 (by positivity) (by positivity)
          _ ≤ _ := hT
  · obtain ⟨hD, -, hP', hx, -, hle⟩ := a3_ph2 hd ht4 hP hB
    have hg0 := a3_g_nonneg hη (hηB B hB)
    simp only [a3_Φ, if_neg hΦB, if_neg hP, hD]
    push_cast
    by_cases hB' : nextB0 d B ≤ t
    · rw [if_pos hB', mul_one]
      calc (d:ℝ) + 1 = ((d:ℝ) + 1) ^ (1:ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
    · rw [if_neg hB', if_neg hP']
      have hη' := hηB (nextB0 d B) (by omega)
      have hs := a3_logb_step hη hx (a3_x_pos_of hη hη') hη' hle
      calc ((d:ℝ) + 1) * ((d:ℝ) + 1) ^ (a3_g η d (nextB0 d B) + 2)
          = ((d:ℝ) + 1) ^ (a3_g η d (nextB0 d B) + 2 + 1) := by
            rw [Real.rpow_add_one (by linarith)]; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb1 (by unfold a3_g at *; linarith)
theorem a3_log3 : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9; linarith
theorem a3_logb_le_two_mul {v : ℝ} (hv : 0 < v) : Real.logb 2 v ≤ 2 * v := by
  unfold Real.logb
  have hl2 := Real.log_two_gt_d9
  have hl2' : 0 < Real.log 2 := by linarith
  rw [div_le_iff₀ hl2']
  have := Real.log_le_sub_one_of_pos hv
  by_cases h : Real.log v ≤ 0
  · nlinarith
  · nlinarith
theorem a3_size_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.size n : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
  have hs : 1 ≤ Nat.size n := by rw [Nat.succ_le_iff, Nat.lt_size]; simpa using hn
  have h1 : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.1 (by omega)
  have h2 : ((2:ℝ) ^ (Nat.size n - 1)) ≤ n := by exact_mod_cast h1
  have h3 : ((Nat.size n - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : ((Nat.size n - 1 : ℕ) : ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hl2]; exact h3
  have h5 : (Nat.size n : ℝ) = ((Nat.size n - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hs]; push_cast; ring
  linarith
theorem a3_size_le_three_log {n : ℕ} (hn : 1 ≤ Real.log n) (hn1 : 1 ≤ n) :
    (Nat.size n : ℝ) ≤ 3 * Real.log n := by
  have h := a3_size_log hn1
  have hl2 := Real.log_two_gt_d9
  have : Real.log n / Real.log 2 ≤ 2 * Real.log n := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith
theorem a3_nat_pow_s : ∀ s, 65 ≤ s → s ≤ 2 ^ (s - 14) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 2 ^ (k + 1 - 14) = 2 * 2 ^ (k - 14) := by
      rw [show k + 1 - 14 = (k - 14) + 1 by omega, pow_succ]; ring
    rw [this]; have := Nat.one_le_two_pow (n := k - 14); omega
theorem a3_logb_le_int (x : ℝ) (n : ℕ) (hx : 0 < x) (h : x ≤ 2 ^ n) : Real.logb 2 x ≤ n := by
  have := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hx h
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
theorem a3_F1 (s d ε ηε : ℝ) (hε : 0 < ε) (hηε : ε / 2 ≤ ηε) (hlogd : 1 ≤ d) (hs : 0 < s)
    (hsle : s ≤ 3 * d) : Real.logb 2 (1024 * s / ηε) ≤ 13 + Real.logb 2 d - Real.logb 2 ε := by
  have hηpos : 0 < ηε := by linarith
  have h1 : 1024 * s / ηε ≤ 6144 * d / ε := by
    rw [div_le_div_iff₀ hηpos hε]; nlinarith
  have h2 : Real.logb 2 (1024 * s / ηε) ≤ Real.logb 2 (6144 * d / ε) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
  rw [Real.logb_div (by positivity) hε.ne', Real.logb_mul (by norm_num) (by positivity)] at h2
  have h3 : Real.logb 2 6144 ≤ 13 := a3_logb_le_int _ 13 (by norm_num) (by norm_num)
  linarith
theorem a3_F2 (w lp : ℝ) (hw : 2 < w) (hw0 : w ≤ 3 * lp) (hlp : 4 ≤ lp) :
    Real.logb 2 (Real.logb 2 w) ≤ Real.logb 2 (Real.log lp) + 2 := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hl2pos : 0 < Real.log 2 := by linarith
  have hlllp : 0 < Real.log lp := Real.log_pos (by linarith)
  have h1 : Real.logb 2 w ≤ Real.logb 2 (3 * lp) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hw0
  rw [Real.logb_mul (by norm_num) (by linarith)] at h1
  have h3 : Real.logb 2 3 ≤ 2 := a3_logb_le_int _ 2 (by norm_num) (by norm_num)
  have h4 : 2 * Real.log 2 ≤ Real.log lp := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by positivity) (by norm_num; linarith)
  have h5 : 2 ≤ Real.log lp / Real.log 2 := by rw [le_div_iff₀ hl2pos]; linarith
  have hlw : Real.logb 2 w ≤ 2 * (Real.log lp / Real.log 2) := by
    have : Real.logb 2 lp = Real.log lp / Real.log 2 := rfl
    linarith
  have hlwpos : 1 < Real.logb 2 w := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) hw
  have h6 := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by linarith) hlw
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_div hlllp.ne' hl2pos.ne',
    Real.logb_self_eq_one (by norm_num)] at h6
  have h7 : -Real.logb 2 (Real.log 2) ≤ 1 := by
    have h8 := Real.one_sub_inv_le_log_of_pos hl2pos
    have h9 : (Real.log 2)⁻¹ ≤ 1 / 0.69 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h10 : -(Real.log 2) ≤ Real.log (Real.log 2) := by norm_num at h9 ⊢; linarith
    have : Real.logb 2 (Real.log 2) = Real.log (Real.log 2) / Real.log 2 := rfl
    rw [this, neg_le, le_div_iff₀ hl2pos]; linarith
  linarith
theorem a3_F3 (X dd lp a w Gε E : ℝ) (hX1 : 1 ≤ X) (h23 : 23 * dd ≤ X) (hdd : 0 ≤ dd)
    (hd1 : dd + 1 ≤ X) (ha : 0 ≤ a) (hw0 : 0 ≤ w) (hwX : w ≤ X * lp) (hlp : 1 ≤ lp)
    (hG : 0 ≤ Gε) (hexp : a + 2 + Gε ≤ E) :
    (23 * dd) ^ (a + 1) * w * (dd + 1) ^ Gε ≤ X ^ E * lp := by
  have hXpos : 0 < X := by linarith
  have h23' : (23 * dd) ^ (a + 1) ≤ X ^ (a + 1) := Real.rpow_le_rpow (by positivity) h23 (by linarith)
  have hd1' : (dd + 1) ^ Gε ≤ X ^ Gε := Real.rpow_le_rpow (by positivity) hd1 hG
  calc (23 * dd) ^ (a + 1) * w * (dd + 1) ^ Gε
      ≤ X ^ (a + 1) * (X * lp) * X ^ Gε := by
        apply mul_le_mul (mul_le_mul h23' hwX hw0 (by positivity)) hd1' (by positivity)
          (by positivity)
    _ = X ^ (a + 1 + 1 + Gε) * lp := by
        rw [Real.rpow_add hXpos (a + 1 + 1) Gε, Real.rpow_add_one (ne_of_gt hXpos) (a + 1)]; ring
    _ ≤ X ^ E * lp :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (by linarith)
theorem a3_F4 (w L G s : ℝ) (hw : 2 < w) (hwL : w ≤ L / 256) (hG : G + 1 ≤ 2 * s) :
    Real.logb 2 (Real.logb 2 w) + G + 1 < L + 2 * s := by
  have h1 : Real.logb 2 (Real.logb 2 w) ≤ 2 * Real.logb 2 w := by
    apply a3_logb_le_two_mul
    exact Real.logb_pos (by norm_num) (by linarith)
  have h2 := a3_logb_le_two_mul (show 0 < w by linarith)
  linarith
theorem analysis : ∃ (c₁ c₂ : ℝ) (d₀ : ℕ), 0 < c₁ ∧ 2 ^ 19 ≤ d₀ ∧
    ∀ (p d : ℕ) (ε : ℝ), p.Prime → 2 < p → d₀ ≤ d → 0 < ε → ε ≤ 1 / 2 →
      bseq d ⌊(4 + 4 * ε) * (d : ℝ)⌋₊ (p - 1) (Nat.size (p - 1) + 2 * Nat.size d) ≤
          ⌊(4 + 4 * ε) * (d : ℝ)⌋₊ ∧
      (∀ B, active0 d ⌊(4 + 4 * ε) * (d : ℝ)⌋₊ B → B ≤ p - 1 → Dg0 d B < p) ∧
      (nprod d ⌊(4 + 4 * ε) * (d : ℝ)⌋₊ (p - 1) (Nat.size (p - 1) + 2 * Nat.size d) : ℝ) ≤
          Qf c₁ c₂ p d ε := by
  refine ⟨72, 20 + |Real.logb 2 (Real.log (Real.log 3))|, 2 ^ 64, by norm_num, by norm_num, ?_⟩
  intro p d ε hp hp2 hd hε hε2
  obtain ⟨t, ht⟩ : ∃ t, t = ⌊(4 + 4 * ε) * (d : ℝ)⌋₊ := ⟨_, rfl⟩
  rw [← ht]
  have hs := a3_size_ge hd
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hdpos : (0:ℝ) < d := by linarith
  have ht4 : 4 * d ≤ t := by
    rw [ht]; apply Nat.le_floor; push_cast; nlinarith
  have ht6 : t ≤ 6 * d := by
    have : (t:ℝ) ≤ (4 + 4 * ε) * d := by rw [ht]; exact Nat.floor_le (by positivity)
    have : (t:ℝ) ≤ 6 * d := by nlinarith
    exact_mod_cast this
  have ht1 : (4 + 4 * ε) * (d:ℝ) < t + 1 := by rw [ht]; exact Nat.lt_floor_add_one _
  have hact : ∀ B, active0 d t B ↔ t < B := fun B => a3_active_iff hd ht4 ht6
  have hxB : ∀ B, t < B → (1 + ε) < a3_x d B ∧ 1 + 1 / (4 * (d:ℝ)) ≤ a3_x d B := by
    intro B hB
    have hB1 : (t:ℝ) + 1 ≤ B := by exact_mod_cast hB
    unfold a3_x
    constructor
    · rw [lt_div_iff₀ (by positivity)]; nlinarith
    · rw [le_div_iff₀ (by positivity)]
      have : (4 * d + 1 : ℝ) ≤ B := by
        have : ((4 * d + 1 : ℕ) : ℝ) ≤ B := by exact_mod_cast (by omega : 4 * d + 1 ≤ B)
        push_cast at this; exact this
      field_simp; linarith
  obtain ⟨ηε, hηε⟩ : ∃ η, η = Real.log (1 + ε) := ⟨_, rfl⟩
  obtain ⟨η', hη'⟩ : ∃ η, η = Real.log (1 + 1 / (4 * (d:ℝ))) := ⟨_, rfl⟩
  have hu : 0 < 1 / (4 * (d:ℝ)) := by positivity
  have hηεpos : 0 < ηε := by rw [hηε]; exact Real.log_pos (by linarith)
  have hη'pos : 0 < η' := by rw [hη']; exact Real.log_pos (by linarith)
  have hηεge : ε / 2 ≤ ηε := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + ε by linarith)
    have e : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp; ring
    rw [e] at this
    have : ε / 2 ≤ ε / (1 + ε) := div_le_div_of_nonneg_left hε.le (by linarith) (by linarith)
    rw [hηε]; linarith
  have hη'ge : 1 / (8 * (d:ℝ)) ≤ η' := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 1 / (4 * (d:ℝ)) by linarith)
    have e : 1 - (1 + 1 / (4 * (d:ℝ)))⁻¹ = 1 / (4 * d + 1) := by field_simp; ring
    rw [e] at this
    have : 1 / (8 * (d:ℝ)) ≤ 1 / (4 * d + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [hη']; linarith
  have hηεle : ηε ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ε by linarith); rw [hηε]; linarith
  have hη'le : η' ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (4 * (d:ℝ)) by linarith)
    have : 1 / (4 * (d:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    rw [hη']; linarith
  have hηεB : ∀ B, t < B → ηε ≤ Real.log (a3_x d B) := fun B hB => by
    rw [hηε]; exact Real.log_le_log (by linarith) (hxB B hB).1.le
  have hη'B : ∀ B, t < B → η' ≤ Real.log (a3_x d B) := fun B hB => by
    rw [hη']; exact Real.log_le_log (by linarith) (hxB B hB).2
  have hsR : (65:ℝ) ≤ Nat.size d := by exact_mod_cast hs
  have hgcap : ∀ η : ℝ, 0 < η → (∀ B, t < B → η ≤ Real.log (a3_x d B)) →
      ∀ B, t < B → ¬ a3_P1 d B → a3_g η d B ≤ Real.logb 2 (1024 * Nat.size d / η) := by
    intro η hη hηB B hB hP
    unfold a3_g
    apply Real.logb_le_logb_of_le (by norm_num) (div_pos (lt_of_lt_of_le hη (hηB B hB)) hη)
    exact div_le_div_of_nonneg_right (a3_logx_le hd1 hP (by omega)) hη.le
  obtain ⟨G', hG'⟩ : ∃ G, G = Real.logb 2 (1024 * Nat.size d / η') := ⟨_, rfl⟩
  obtain ⟨Gε, hGε⟩ : ∃ G, G = Real.logb 2 (1024 * Nat.size d / ηε) + 2 := ⟨_, rfl⟩
  have hG'0 : 0 ≤ G' := by
    rw [hG']; exact Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hη'pos]; linarith)
  have hGε0 : 0 ≤ Gε := by
    have : 0 ≤ Real.logb 2 (1024 * Nat.size d / ηε) :=
      Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hηεpos]; linarith)
    rw [hGε]; linarith
  have hG'le : G' + 1 ≤ 2 * (Nat.size d : ℝ) := by
    have hN : 8192 * Nat.size d * d ≤ 2 ^ (2 * Nat.size d - 1) := by
      have h1 := a3_nat_pow_s (Nat.size d) hs
      have h2 : d < 2 ^ Nat.size d := Nat.lt_size_self d
      have : 2 ^ (2 * Nat.size d - 1) = 2 ^ 13 * 2 ^ (Nat.size d - 14) * 2 ^ Nat.size d := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [this]
      have := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 13) h1) h2.le
      norm_num at this ⊢; linarith
    have hNR : (8192 * (Nat.size d : ℝ) * d) ≤ 2 ^ (2 * Nat.size d - 1) := by exact_mod_cast hN
    have h1 : 1024 * (Nat.size d : ℝ) / η' ≤ 8192 * Nat.size d * d := by
      rw [div_le_iff₀ hη'pos]
      have : 1 ≤ 8 * (d:ℝ) * η' := by
        have := mul_le_mul_of_nonneg_left hη'ge (show (0:ℝ) ≤ 8 * d by positivity)
        rw [mul_one_div_cancel (by positivity)] at this; linarith
      nlinarith
    have h2 := a3_logb_le_int _ _ (by positivity) (le_trans h1 hNR)
    have : ((2 * Nat.size d - 1 : ℕ) : ℝ) = 2 * Nat.size d - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this] at h2; rw [hG']; linarith
  have hlogd : 1 ≤ Real.log d := by
    have : Real.log 3 ≤ Real.log d := Real.log_le_log (by norm_num) (by
      have : (3:ℝ) ≤ 2 ^ 64 := by norm_num
      have h2 : ((2 ^ 64 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd
      push_cast at h2; linarith)
    linarith [a3_log3]
  have hsle : (Nat.size d : ℝ) ≤ 3 * Real.log d := a3_size_le_three_log hlogd hd1
  have hp3 : (3:ℝ) ≤ p := by exact_mod_cast hp2
  have hlogp : 1 ≤ Real.log p := by
    have := Real.log_le_log (by norm_num) hp3; linarith [a3_log3]
  have hGεle : Gε ≤ 15 + Real.logb 2 (Real.log d) - Real.logb 2 ε := by
    have := a3_F1 (Nat.size d) (Real.log d) ε ηε hε hηεge hlogd (by linarith) hsle
    rw [hGε]; linarith
  have hlogp' : Real.log (Real.log 3) ≤ Real.log (Real.log p) :=
    Real.log_le_log (by linarith [a3_log3]) (Real.log_le_log (by norm_num) hp3)
  have hE1 : Real.logb 2 (Real.log (Real.log 3)) ≤ Real.logb 2 (Real.log (Real.log p)) :=
    Real.logb_le_logb_of_le (by norm_num) (Real.log_pos a3_log3) hlogp'
  have hlb0 : 0 ≤ Real.logb 2 (Real.log d) := Real.logb_nonneg (by norm_num) hlogd
  have hle0 : Real.logb 2 ε ≤ 0 := Real.logb_nonpos (by norm_num) hε.le (by linarith)
  have habs := neg_abs_le (Real.logb 2 (Real.log (Real.log 3)))
  obtain ⟨E, hE⟩ : ∃ E, E = Real.logb 2 (Real.log (Real.log p)) + Real.logb 2 (Real.log d) -
      Real.logb 2 ε + (20 + |Real.logb 2 (Real.log (Real.log 3))|) := ⟨_, rfl⟩
  have hE20 : 20 + Real.logb 2 (Real.log d) - Real.logb 2 ε ≤ E := by rw [hE]; linarith
  have hX1 : (1:ℝ) ≤ 72 * d := by linarith
  have hXE : 1 ≤ ((72:ℝ) * d) ^ E := Real.one_le_rpow hX1 (by linarith)
  have hQ : Qf 72 (20 + |Real.logb 2 (Real.log (Real.log 3))|) p d ε =
      ((72:ℝ) * d) ^ E * Real.log p := by
    unfold Qf; rw [hE]
  have hterm : bseq d t (p - 1) (Nat.size (p - 1) + 2 * Nat.size d) ≤ t := by
    by_cases hB0 : p - 1 ≤ t
    · exact le_trans (a3_bseq_le _ _ _ _) hB0
    · apply a3_gamma d t (p - 1) hd ht4 ht6 η' G' hη'pos hη'B
        (fun B hB hP => by rw [hG']; exact hgcap η' hη'pos hη'B B hB hP) hG'0
      split_ifs with hP
      · have hw := a3_w_big hd hP
        have hL : zM d (p - 1) ≤ Nat.size (p - 1) := a3_zM_le (by omega)
        have hwz : a3_w d (p - 1) ≤ (Nat.size (p - 1) : ℝ) / 256 := by
          unfold a3_w; linarith
        have := a3_F4 _ _ _ _ hw hwz hG'le
        unfold a3_a; push_cast; linarith
      · have := hgcap η' hη'pos hη'B (p - 1) (by omega) hP
        rw [← hG'] at this
        push_cast; linarith
  refine ⟨hterm, ?_, ?_⟩
  · intro B hB hBp
    by_cases hP : a3_P1 d B
    · have := (phase1_step d B (le_trans (by norm_num) hd) hP).2.1; omega
    · have := (phase2_step d B hd1 hP (by have := hB.1; omega)).1; have := hB.1; omega
  · have hphi := a3_phi d t (p - 1) hd ht4 ht6 ηε Gε hηεpos hηεB
      (fun B hB hP => by have := hgcap ηε hηεpos hηεB B hB hP; rw [hGε]; linarith) hGε0
      (Nat.size (p - 1) + 2 * Nat.size d)
    have h1 : a3_Φ d t ηε Gε (bseq d t (p - 1) (Nat.size (p - 1) + 2 * Nat.size d)) = 1 := by
      unfold a3_Φ; rw [if_pos hterm]
    rw [h1, mul_one] at hphi
    refine le_trans hphi ?_
    rw [hQ]
    unfold a3_Φ
    split_ifs with hB0 hP
    · calc (1:ℝ) = 1 * 1 := by ring
        _ ≤ ((72:ℝ) * d) ^ E * Real.log p := mul_le_mul hXE hlogp (by norm_num) (by positivity)
    · 
      have hw := a3_w_big hd hP
      have ha := a3_a_pos hd hP
      have hL : zM d (p - 1) ≤ Nat.size (p - 1) := a3_zM_le (by omega)
      have hp1 : 1 ≤ p - 1 := by omega
      have h2p : 2 ^ (Nat.size d + 3) ≤ p - 1 := Nat.lt_size.1 (by unfold a3_P1 at hP; omega)
      have h1024 : 2 ^ 1024 ≤ p - 1 :=
        Nat.lt_size.1 (show 1024 < Nat.size (p - 1) by unfold a3_P1 at hP; omega)
      have hpR : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
      have h3p : (3:ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
        have h8 : 8 ≤ 2 ^ (Nat.size d + 3) := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast (by omega : 3 ≤ p - 1)
      have hlogp1 : 1 ≤ Real.log ((p - 1 : ℕ) : ℝ) := by
        have := Real.log_le_log (by norm_num) h3p; linarith [a3_log3]
      have hlogpp : Real.log ((p - 1 : ℕ) : ℝ) ≤ Real.log p := Real.log_le_log (by positivity) hpR
      have hL3 : (Nat.size (p - 1) : ℝ) ≤ 3 * Real.log p := by
        have := a3_size_le_three_log hlogp1 hp1; linarith
      have hw0 : a3_w d (p - 1) ≤ 3 * Real.log p := by unfold a3_w; linarith
      have hlogp4 : 4 ≤ Real.log p := by
        have h2 : ((2:ℝ) ^ 1024) ≤ p := by
          have : 2 ^ 1024 ≤ p := Nat.le_trans h1024 (Nat.sub_le p 1)
          exact_mod_cast this
        have h3 := Real.log_le_log (by positivity) h2
        rw [Real.log_pow] at h3
        have := Real.log_two_gt_d9; push_cast at h3; linarith
      have haa := a3_F2 _ _ hw hw0 hlogp4
      apply a3_F3 (72 * d) d (Real.log p) (a3_a d (p - 1)) (a3_w d (p - 1)) Gε E hX1
        (by linarith) (by linarith) (by linarith) ha.le (by linarith)
        (le_trans hw0 (mul_le_mul_of_nonneg_right (by linarith) (by linarith))) hlogp hGε0
      have hab0 := abs_nonneg (Real.logb 2 (Real.log (Real.log 3)))
      unfold a3_a; rw [hE]; linarith
    · 
      have hg := hgcap ηε hηεpos hηεB (p - 1) (by omega) hP
      have h1 : ((d:ℝ) + 1) ^ (a3_g ηε d (p - 1) + 2) ≤ ((d:ℝ) + 1) ^ Gε :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hGε]; linarith)
      have h2 : ((d:ℝ) + 1) ^ Gε ≤ ((72:ℝ) * d) ^ Gε :=
        Real.rpow_le_rpow (by positivity) (by linarith) hGε0
      have h3 : ((72:ℝ) * d) ^ Gε ≤ ((72:ℝ) * d) ^ E :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      calc ((d:ℝ) + 1) ^ (a3_g ηε d (p - 1) + 2) ≤ ((72:ℝ) * d) ^ E :=
            le_trans h1 (le_trans h2 h3)
        _ ≤ ((72:ℝ) * d) ^ E * Real.log p := le_mul_of_one_le_right (by positivity) hlogp
end PEDS
namespace PEDS
open PolyEvalDS.LargeChar
universe u
theorem ip_range_filter (n s : ℕ) :
    (List.range n).filter (fun i => decide (i < s)) = List.range (min n s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n < s
    · rw [show min (n+1) s = n + 1 by omega, show min n s = n by omega, List.range_succ]
      simp [h]
    · rw [show min (n+1) s = s by omega, show min n s = s by omega]
      simp [h]
theorem ip_rng_eq {α : Type} (bud : List α) (s : ℕ) (h : s ≤ bud.length) : rng bud s = List.range s := by
  unfold rng; rw [ip_range_filter, Nat.min_eq_right h]
theorem ip_powW {α : Type} (bud : List α) (x e : ℕ) (h : e ≤ bud.length) : powW bud x e = x ^ e := by
  unfold powW; rw [ip_rng_eq bud e h]
  induction e with
  | zero => simp
  | succ e ih => rw [List.range_succ, List.foldl_append, ih (by omega)]; simp [pow_succ]
theorem ip_geomW {α : Type} (bud : List α) (D r : ℕ) (h : r - 1 ≤ bud.length) :
    geomW bud D r = ∑ i ∈ Finset.range (r - 1), D ^ i := by
  unfold geomW; rw [ip_rng_eq bud _ h]
  generalize r - 1 = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ']
    simp [Finset.sum_mul, pow_succ]
theorem ip_horner_foldl (k acc : ℕ) (l : List ℕ) :
    l.foldl (fun a x => a * k + x) acc = acc * k ^ l.length + l.foldl (fun a x => a * k + x) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (0 * k + x)]; ring
theorem ip_horner_cons (k x : ℕ) (xs : List ℕ) :
    horner k (x :: xs) = x * k ^ xs.length + horner k xs := by
  unfold horner; simp only [List.foldl_cons]; rw [ip_horner_foldl]; simp
theorem ip_digit_state (β a m : ℕ) :
    ((List.range m).foldl (fun st _ => (st.1 / β, st.1 % β :: st.2)) (a, ([] : List ℕ))).1 = a / β ^ m ∧
    ((List.range m).foldl (fun st _ => (st.1 / β, st.1 % β :: st.2)) (a, ([] : List ℕ))).2.length = m ∧
    (∀ x ∈ ((List.range m).foldl (fun st _ => (st.1 / β, st.1 % β :: st.2)) (a, ([] : List ℕ))).2,
        1 ≤ β → x ≤ β - 1) ∧
    a / β ^ m * β ^ m +
      horner β ((List.range m).foldl (fun st _ => (st.1 / β, st.1 % β :: st.2)) (a, ([] : List ℕ))).2 = a := by
  induction m with
  | zero => simp [horner]
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1, Nat.div_div_eq_div_mul, pow_succ]
    · simp [h2]
    · intro x hx hβ
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
      · exact h3 x hx hβ
    · rw [ip_horner_cons, h2, h1]
      have key : a / β ^ m / β * β ^ (m + 1) + a / β ^ m % β * β ^ m = a / β ^ m * β ^ m := by
        conv_rhs => rw [← Nat.div_add_mod' (a / β ^ m) β]
        ring
      rw [Nat.div_div_eq_div_mul, ← pow_succ] at key
      linarith
theorem horner_digits {α : Type} (bud : List α) (β r a : ℕ) (h : r - 1 ≤ bud.length) :
    horner β (digitsW bud β r a) = a := by
  unfold digitsW; rw [ip_rng_eq bud _ h]
  obtain ⟨h1, h2, -, h4⟩ := ip_digit_state β a (r - 1)
  rw [ip_horner_cons, h1, h2, h4]
theorem ip_horner_le (k c : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x ≤ c) :
    horner k l ≤ c * ∑ i ∈ Finset.range l.length, k ^ i := by
  induction l with
  | nil => simp [horner]
  | cons x xs ih =>
    rw [ip_horner_cons, List.length_cons, Finset.sum_range_succ, mul_add]
    have hx := hl x (by simp)
    have := ih (fun y hy => hl y (by simp [hy]))
    have : x * k ^ xs.length ≤ c * k ^ xs.length := Nat.mul_le_mul_right _ hx
    omega
theorem horner_digits_le {α : Type} (bud : List α) (β r a B D k : ℕ) (h : r - 1 ≤ bud.length)
    (hβ : 1 ≤ β) (hr : 1 ≤ r) (ha : a ≤ B) (hk : k ≤ D) :
    horner k (digitsW bud β r a) ≤
      (β - 1) * geomW bud D r + B / powW bud β (r - 1) * powW bud D (r - 1) := by
  rw [ip_geomW bud D r h, ip_powW bud _ _ h, ip_powW bud _ _ h]
  unfold digitsW; rw [ip_rng_eq bud _ h]
  obtain ⟨h1, h2, h3, -⟩ := ip_digit_state β a (r - 1)
  rw [ip_horner_cons, h1, h2]
  have t1 := ip_horner_le k (β - 1) _ (fun x hx => h3 x hx hβ)
  rw [h2] at t1
  have t2 : (β - 1) * ∑ i ∈ Finset.range (r - 1), k ^ i ≤ (β - 1) * ∑ i ∈ Finset.range (r - 1), D ^ i :=
    Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left hk i)
  have t3 : a / β ^ (r - 1) * k ^ (r - 1) ≤ B / β ^ (r - 1) * D ^ (r - 1) :=
    Nat.mul_le_mul (Nat.div_le_div_right ha) (Nat.pow_le_pow_left hk _)
  linarith
section modular
variable {p : ℕ} [Fact p.Prime]
theorem ip_prodM_aux (xs : List ℕ) (acc : ℕ) :
    ((xs.foldl (fun s x => s * x % p) acc : ℕ) : ZMod p) =
      (acc : ZMod p) * (xs.map (fun x : ℕ => (x : ZMod p))).prod := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.prod_cons]; rw [ih]; simp [mul_assoc]
theorem ip_prodM_cast (xs : List ℕ) :
    ((prodM p xs : ℕ) : ZMod p) = (xs.map (fun x : ℕ => (x : ZMod p))).prod := by
  unfold prodM; rw [ip_prodM_aux]; simp
theorem ip_subM_cast (a b : ℕ) : ((subM p a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  unfold subM
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hb : b % p ≤ a % p + p := by have := Nat.mod_lt b hp; omega
  rw [ZMod.natCast_mod, Nat.cast_sub hb, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self]
  ring
theorem ip_V_foldl (bs : List Bool) (v : ℕ) :
    bs.foldl (fun v b => 2 * v + (if b then 1 else 0)) v =
      v * 2 ^ bs.length + bs.foldl (fun v b => 2 * v + (if b then 1 else 0)) 0 := by
  induction bs generalizing v with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (2 * 0 + _)]; ring
theorem ip_powM_aux (x : ℕ) (bs : List Bool) (acc : ℕ) :
    ((bs.foldl (fun acc b => if b then acc * acc % p * x % p else acc * acc % p) acc : ℕ) : ZMod p) =
      (acc : ZMod p) ^ (2 ^ bs.length) *
        (x : ZMod p) ^ (bs.foldl (fun v b => 2 * v + (if b then 1 else 0)) 0) := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ip_V_foldl bs (2 * 0 + _)]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, mul_zero,
      zero_add, mul_one] <;> ring
theorem ip_bits_val (e : ℕ) :
    (Nat.bits e).reverse.foldl (fun v b => 2 * v + (if b then 1 else 0)) 0 = e := by
  rw [List.foldl_reverse]
  induction e using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, List.foldr_cons, ih, Nat.bit_val]
    cases b <;> simp
theorem ip_powM_cast (x e : ℕ) : ((powM p x e : ℕ) : ZMod p) = (x : ZMod p) ^ e := by
  unfold powM; rw [ip_powM_aux, ip_bits_val]; simp
theorem ip_fermat_inv (y : ZMod p) (hy : y ≠ 0) : y ^ (p - 2) = y⁻¹ := by
  have h1 := ZMod.pow_card_sub_one_eq_one hy
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, h1]
theorem ip_list_finset (D k : ℕ) (φ : ℕ → ZMod p) :
    ((((List.range (D + 1)).filter (fun l => decide (l ≠ k))).map φ).prod) =
      ∏ l ∈ (Finset.range (D + 1)).erase k, φ l := by
  rw [← List.prod_toFinset φ ((List.nodup_range).filter _)]
  congr 1
  ext x; simp [List.mem_filter, and_comm]
theorem ip_natCast_ne (k l : ℕ) (hk : k < p) (hl : l < p) (h : k ≠ l) : (k : ZMod p) ≠ (l : ZMod p) := by
  rw [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl]; exact h
theorem ip_coef_zmod {γ : Type} (pad : List γ) (β D k : ℕ) (hk : k ≤ D) (hDp : D < p)
    (hpad : D + 1 ≤ pad.length) :
    ((coefW pad p β D k : ℕ) : ZMod p) =
      (∏ l ∈ (Finset.range (D + 1)).erase k, ((β : ZMod p) - l)) *
        (∏ l ∈ (Finset.range (D + 1)).erase k, ((k : ZMod p) - l))⁻¹ := by
  unfold coefW
  rw [ip_rng_eq pad _ hpad, ZMod.natCast_mod, Nat.cast_mul, ip_powM_cast, ip_prodM_cast, ip_prodM_cast,
    List.map_map, List.map_map]
  have e1 : ((fun x : ℕ => (x : ZMod p)) ∘ subM p β) = fun l : ℕ => (β : ZMod p) - l := by
    funext l; simp [ip_subM_cast]
  have e2 : ((fun x : ℕ => (x : ZMod p)) ∘ subM p k) = fun l : ℕ => (k : ZMod p) - l := by
    funext l; simp [ip_subM_cast]
  rw [e1, e2, ip_list_finset, ip_list_finset, ip_fermat_inv]
  rw [Finset.prod_ne_zero_iff]
  intro l hl
  simp only [Finset.mem_erase, Finset.mem_range] at hl
  exact sub_ne_zero.mpr (ip_natCast_ne k l (by omega) (by omega) (Ne.symm hl.1))
end modular
section curve
open Polynomial
theorem ip_lagrange {F : Type*} [Field F] (h : F[X]) (D : ℕ) (v : ℕ → F)
    (hinj : Set.InjOn v (Finset.range (D + 1) : Set ℕ)) (hdeg : h.natDegree ≤ D) (x : F) :
    h.eval x = ∑ k ∈ Finset.range (D + 1),
      (∏ l ∈ (Finset.range (D + 1)).erase k, ((v k - v l)⁻¹ * (x - v l))) * h.eval (v k) := by
  have hlt : h.degree < (Finset.range (D + 1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  conv_lhs => rw [Lagrange.eq_interpolate hinj hlt]
  simp only [Lagrange.interpolate, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum, eval_mul, eval_C,
    Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_X, eval_sub]
  apply Finset.sum_congr rfl; intro k _; ring
theorem ip_gfold_eval {F : Type*} [Field F] (c : ℕ) (l : List ℕ) (P : F[X]) (m : ℕ)
    (hP : P.eval (c : F) = (m : F)) :
    (l.foldl (fun P (x : ℕ) => P * X + C (x : F)) P).eval (c : F) =
      ((l.foldl (fun a x => a * c + x) m : ℕ) : F) := by
  induction l generalizing P m with
  | nil => simpa using hP
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih; simp [hP]
theorem ip_gfold_deg {F : Type*} [Field F] (l : List ℕ) (P : F[X]) :
    (l.foldl (fun P (x : ℕ) => P * X + C (x : F)) P).natDegree ≤ P.natDegree + l.length := by
  induction l generalizing P with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine (ih _).trans ?_
    have h1 : (P * X + C (x : F)).natDegree ≤ P.natDegree + 1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact natDegree_mul_le.trans (by simpa using natDegree_X_le)
    omega
end curve
theorem ip_cell_eval {p : ℕ} {F : Type u} [Field F] [Algebra (ZMod p) F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) (x : Fin n → ℕ) :
    cellValue p f x = MvPolynomial.eval (fun i => ((x i : ℕ) : F)) f := by
  unfold cellValue; simp [map_natCast]
theorem interp {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra (ZMod p) F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) (d : ℕ) (hf : f.totalDegree ≤ d) {α γ : Type}
    (bud : List α) (pad : List γ) (β r D : ℕ) (hr : 1 ≤ r) (hbud : r - 1 ≤ bud.length)
    (hD : (r - 1) * d ≤ D) (hDp : D < p) (hpad : D + 1 ≤ pad.length) (a : Fin n → ℕ) :
    cellValue p f a = ∑ k ∈ Finset.range (D + 1),
      ((coefW pad p β D k : ℕ) : F) * cellValue p f (fun j => horner k (digitsW bud β r (a j))) := by
  classical
  set st : Fin n → ℕ × List ℕ := fun j =>
    (List.range (r - 1)).foldl (fun st _ => (st.1 / β, st.1 % β :: st.2)) (a j, ([] : List ℕ)) with hst
  have hdig : ∀ j, digitsW bud β r (a j) = (st j).1 :: (st j).2 := by
    intro j; unfold digitsW; rw [ip_rng_eq bud _ hbud]
  have hlen : ∀ j, (st j).2.length = r - 1 := fun j => (ip_digit_state β (a j) (r - 1)).2.1
  let g : Fin n → Polynomial F := fun j =>
    (st j).2.foldl (fun P (x : ℕ) => P * Polynomial.X + Polynomial.C (x : F)) (Polynomial.C ((st j).1 : F))
  have hg_eval : ∀ (c : ℕ) j, (g j).eval (c : F) = ((horner c (digitsW bud β r (a j)) : ℕ) : F) := by
    intro c j
    rw [hdig j]
    unfold horner
    simp only [List.foldl_cons, zero_mul, zero_add]
    exact ip_gfold_eval c _ _ _ (by simp)
  have hg_deg : ∀ j, (g j).natDegree ≤ r - 1 := by
    intro j
    refine (ip_gfold_deg _ _).trans ?_
    simp [hlen j]
  let h : Polynomial F := MvPolynomial.eval₂ Polynomial.C g f
  have h_eval : ∀ z : F, h.eval z = MvPolynomial.eval (fun j => (g j).eval z) f := by
    intro z
    have := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom z) Polynomial.C g f
    simp only [Polynomial.coe_evalRingHom] at this
    rw [show h.eval z = Polynomial.eval z (MvPolynomial.eval₂ Polynomial.C g f) from rfl, this]
    have hc : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id F := by
      ext; simp
    rw [hc]; rfl
  have h_deg : h.natDegree ≤ D := by
    show (MvPolynomial.eval₂ Polynomial.C g f).natDegree ≤ D
    rw [MvPolynomial.eval₂_eq]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have h1 : ∑ i ∈ m.support, (g i ^ m i).natDegree ≤ ∑ i ∈ m.support, m i * (r - 1) :=
      Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hg_deg i))
    have h2 : ∑ i ∈ m.support, m i ≤ d := by
      have := MvPolynomial.le_totalDegree hm
      exact le_trans (by simp [Finsupp.sum]) (this.trans hf)
    have h3 : ∑ i ∈ m.support, m i * (r - 1) = (∑ i ∈ m.support, m i) * (r - 1) := by
      rw [Finset.sum_mul]
    have h4 : (∑ i ∈ m.support, m i) * (r - 1) ≤ d * (r - 1) := Nat.mul_le_mul_right _ h2
    have h5 : d * (r - 1) ≤ D := by rw [mul_comm]; exact hD
    omega
  have hinj : Set.InjOn (fun k : ℕ => (k : F)) (Finset.range (D + 1) : Set ℕ) := by
    intro k hk l hl hkl
    simp only [Finset.coe_range, Set.mem_Iio] at hk hl
    have : algebraMap (ZMod p) F (k : ZMod p) = algebraMap (ZMod p) F (l : ZMod p) := by
      simpa [map_natCast] using hkl
    have := (algebraMap (ZMod p) F).injective this
    by_contra hne
    exact ip_natCast_ne k l (by omega) (by omega) hne this
  have hL := ip_lagrange h D (fun k : ℕ => (k : F)) hinj h_deg (β : F)
  rw [ip_cell_eval]
  have hlhs : MvPolynomial.eval (fun i => ((a i : ℕ) : F)) f = h.eval (β : F) := by
    rw [h_eval]; refine congrArg (fun v => MvPolynomial.eval v f) ?_
    funext j; rw [hg_eval, horner_digits bud β r (a j) hbud]
  rw [hlhs, hL]
  apply Finset.sum_congr rfl
  intro k hk
  have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [ip_cell_eval]
  have hk' : MvPolynomial.eval (fun i => ((horner k (digitsW bud β r (a i)) : ℕ) : F)) f =
      h.eval (k : F) := by
    rw [h_eval]; refine congrArg (fun v => MvPolynomial.eval v f) ?_
    funext j; rw [hg_eval]
  rw [hk']
  congr 1
  have hz := ip_coef_zmod pad β D k hkD hDp hpad
  have : ((coefW pad p β D k : ℕ) : F) = algebraMap (ZMod p) F ((coefW pad p β D k : ℕ) : ZMod p) := by
    rw [map_natCast]
  rw [this, hz, map_mul, map_inv₀, map_prod, map_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l _
  simp [map_natCast, mul_comm]
end PEDS
namespace PEDS
open PolyEvalDS.LargeChar
universe u v
theorem al_sum_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (f : α → List β) (h : β → M) :
    ((l.flatMap f).map h).sum = (l.map (fun a => ((f a).map h).sum)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]
theorem al_sum_range {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem al_rng_eq {α : Type} (bud : List α) (s : ℕ) (h : s ≤ bud.length) : rng bud s = List.range s := by
  have key : ∀ L, (List.range L).filter (fun i => decide (i < s)) = List.range (min s L) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [List.range_succ, List.filter_append, ih]
      by_cases hL : L < s
      · rw [show min s (L + 1) = L + 1 by omega, show min s L = L by omega, List.range_succ]
        simp [hL]
      · rw [show min s (L + 1) = s by omega, show min s L = s by omega]
        simp [hL]
  unfold rng; rw [key]; congr 1; omega
theorem al_getD_map (l : List ℕ) (g : ℕ → ℕ) (j : ℕ) (hj : j < l.length) :
    (l.map g).getD j 0 = g (l.getD j 0) := by
  simp [List.getD_eq_getElem?_getD, hj]
theorem al_nchild_pos {α : Type} (bud : List α) (d t B : ℕ) : 1 ≤ nchildW bud d t B := by
  unfold nchildW; split <;> omega
theorem al_nprod_pos {α : Type} (bud : List α) (d t B0 : ℕ) : ∀ i, 1 ≤ nprodW bud d t B0 i
  | 0 => le_refl _
  | i + 1 => by
    simp only [nprodW]
    have h1 := al_nprod_pos bud d t B0 i
    have h2 := al_nchild_pos bud d t (bseqW bud d t B0 i)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
theorem al_nprod_mono {α : Type} (bud : List α) (d t B0 : ℕ) {i j : ℕ} (h : i ≤ j) :
    nprodW bud d t B0 i ≤ nprodW bud d t B0 j := by
  induction h with
  | refl => exact le_refl _
  | step _ ih =>
    simp only [nprodW]
    exact le_trans ih (Nat.le_mul_of_pos_right _ (al_nchild_pos _ _ _ _))
theorem al_cast_mod {p : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F] (x : ℕ) :
    ((x % p : ℕ) : F) = (x : F) := by
  rw [← map_natCast (algebraMap (ZMod p) F), ← map_natCast (algebraMap (ZMod p) F) x, ZMod.natCast_mod]
def al_Inv (p d t B0 : ℕ) (w : List Bool) (n : ℕ) (a : Fin n → ℕ) (i : ℕ)
    (st : ℕ × List (List ℕ × ℕ)) : Prop :=
  st.1 = bseqW w d t B0 i ∧ st.2.length = nprodW w d t B0 i ∧
  (∀ x ∈ st.2, x.1.length = n ∧ ∀ v ∈ x.1, v ≤ bseqW w d t B0 i) ∧
  ∀ (F : Type v) [Field F] [Algebra (ZMod p) F] (f : MvPolynomial (Fin n) F), f.totalDegree ≤ d →
    (st.2.map (fun x => ((x.2 : ℕ) : F) * cellValue p f (fun j => x.1.getD j 0))).sum = cellValue p f a
theorem al_step {p : ℕ} [Fact p.Prime] (d t B0 : ℕ) (w : List Bool) (pad : List Unit) {n : ℕ}
    (a : Fin n → ℕ) (i : ℕ) (hi : nprodW w d t B0 (i + 1) ≤ pad.length)
    (hvalid : activeW w d t (bseqW w d t B0 i) = true →
        DgW w d (bseqW w d t B0 i) < p ∧ (planW w d (bseqW w d t B0 i)).2 - 1 ≤ w.length ∧
        1 ≤ (planW w d (bseqW w d t B0 i)).1 ∧ 1 ≤ (planW w d (bseqW w d t B0 i)).2)
    (st : ℕ × List (List ℕ × ℕ)) (h : al_Inv.{v} p d t B0 w n a i st) :
    al_Inv.{v} p d t B0 w n a (i + 1) (lstep w pad p d t st) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hmd : md p = p := if_neg (Fact.out : p.Prime).ne_zero
  by_cases hA : activeW w d t (bseqW w d t B0 i) = true
  · 
    set B := bseqW w d t B0 i with hBdef
    have hnch : nchildW w d t B = DgW w d B + 1 := by simp [nchildW, hA]
    have hnp : nprodW w d t B0 (i + 1) = nprodW w d t B0 i * (DgW w d B + 1) := by
      simp only [nprodW]; rw [← hBdef, hnch]
    have hcap : nchildW w d t st.1 * st.2.length ≤ pad.length := by
      rw [h1, h2, hnch, mul_comm, ← hnp]; exact hi
    have hls : lstep w pad p d t st = (nextBW w d st.1, stepPts w pad p d st.1 st.2) := by
      simp [lstep, h1, hA, hcap.trans_eq' (by rw [h1])]
    obtain ⟨hDp, hbud, hβ, hr⟩ := hvalid hA
    set D := DgW w d B with hDdef
    have hpos := al_nprod_pos w d t B0 i
    have hD1 : D + 1 ≤ pad.length := by
      rw [hnp] at hi
      exact le_trans (Nat.le_mul_of_pos_left _ hpos) hi
    have hrng : rng pad (D + 1) = List.range (D + 1) := al_rng_eq pad _ hD1
    rw [hls, h1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show nextBW w d B = bseqW w d t B0 (i + 1)
      simp [bseqW, bstepW, ← hBdef, hA]
    · show (stepPts w pad p d B st.2).length = nprodW w d t B0 (i + 1)
      rw [hnp, ← h2]
      unfold stepPts
      rw [← hDdef, hrng, List.length_flatMap]
      simp
    · intro x hx
      unfold stepPts at hx
      simp only [List.mem_flatMap, List.mem_map] at hx
      obtain ⟨y, hy, kc, ⟨k, _, rfl⟩, rfl⟩ := hx
      have hbs : bseqW w d t B0 (i + 1) = nextBW w d B := by simp [bseqW, bstepW, ← hBdef, hA]
      refine ⟨by simp [(h3 y hy).1], ?_⟩
      intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨u, _, rfl⟩ := hv
      rw [hbs]; exact min_le_right _ _
    · intro F _ _ f hf
      rw [← h4 F f hf]
      unfold stepPts
      rw [← hDdef, hrng, al_sum_flatMap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      obtain ⟨hxl, hxb⟩ := h3 x hx
      rw [List.map_map, List.map_map]
      have hcell : ∀ k ∈ List.range (D + 1),
          (fun j : Fin n => (x.1.map (fun a => min (horner k (digitsW w (planW w d B).1
              (planW w d B).2 a)) (nextBW w d B))).getD j 0) =
          (fun j : Fin n => horner k (digitsW w (planW w d B).1 (planW w d B).2 (x.1.getD j 0))) := by
        intro k hk
        funext j
        have hj : (j : ℕ) < x.1.length := by rw [hxl]; exact j.2
        rw [al_getD_map _ _ _ hj]
        apply min_eq_left
        have hmem : x.1.getD j 0 ∈ x.1 := by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
        have := horner_digits_le w (planW w d B).1 (planW w d B).2 (x.1.getD j 0) B D k hbud hβ hr
          (hxb _ hmem) (by simpa using hk)
        simpa [nextBW, ← hDdef] using this
      rw [List.map_congr_left (fun k hk => by
        simp only [Function.comp_apply]
        rw [hcell k hk, hmd, al_cast_mod, Nat.cast_mul, mul_assoc])]
      rw [List.sum_map_mul_left, al_sum_range]
      congr 1
      rw [interp (p := p) f d hf w pad (planW w d B).1 (planW w d B).2 D hr hbud
        (by rw [hDdef]; rfl) hDp hD1 (fun j => x.1.getD j 0)]
  · 
    have hA' : activeW w d t (bseqW w d t B0 i) = false := by simpa using hA
    have hls : lstep w pad p d t st = st := by simp [lstep, h1, hA']
    have hbs : bseqW w d t B0 (i + 1) = bseqW w d t B0 i := by simp [bseqW, bstepW, hA']
    have hnp : nprodW w d t B0 (i + 1) = nprodW w d t B0 i := by simp [nprodW, nchildW, hA']
    rw [hls]
    exact ⟨h1.trans hbs.symm, h2.trans hnp.symm, by rw [hbs]; exact h3, h4⟩
theorem runA_spec {p : ℕ} [Fact p.Prime] (d t B0 : ℕ) (w : List Bool) (pad : List Unit) {n : ℕ}
    (a : Fin n → ℕ) (ha : ∀ j, a j ≤ B0)
    (hterm : bseqW w d t B0 (pad.length + w.length) ≤ t)
    (hvalid : ∀ i, activeW w d t (bseqW w d t B0 i) = true →
        DgW w d (bseqW w d t B0 i) < p ∧ (planW w d (bseqW w d t B0 i)).2 - 1 ≤ w.length ∧
        1 ≤ (planW w d (bseqW w d t B0 i)).1 ∧ 1 ≤ (planW w d (bseqW w d t B0 i)).2)
    (hcap : nprodW w d t B0 (pad.length + w.length) ≤ pad.length) :
    (runA w pad p d t B0 (List.ofFn a)).2.length = nprodW w d t B0 (pad.length + w.length) ∧
    (∀ x ∈ (runA w pad p d t B0 (List.ofFn a)).2, x.1.length = n ∧ ∀ v ∈ x.1, v ≤ t) ∧
    ∀ (F : Type u) [Field F] [Algebra (ZMod p) F] (f : MvPolynomial (Fin n) F), f.totalDegree ≤ d →
      ((runA w pad p d t B0 (List.ofFn a)).2.map
          (fun x => ((x.2 : ℕ) : F) * cellValue p f (fun j => x.1.getD j 0))).sum = cellValue p f a := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmd : md p = p := if_neg (Fact.out : p.Prime).ne_zero
  have hinit : al_Inv.{u} p d t B0 w n a 0 (B0, [(List.ofFn a, 1 % md p)]) := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      refine ⟨by simp, ?_⟩
      intro v hv
      rw [List.mem_ofFn] at hv
      obtain ⟨j, rfl⟩ := hv
      exact ha j
    · intro F _ _ f _
      have h1 : 1 % md p = 1 := by rw [hmd]; exact Nat.mod_eq_of_lt (by omega)
      simp [h1, List.getD_eq_getElem?_getD]
  have key : ∀ N, N ≤ pad.length + w.length →
      al_Inv.{u} p d t B0 w n a N ((List.range N).foldl (fun st _ => lstep w pad p d t st)
        (B0, [(List.ofFn a, 1 % md p)])) := by
    intro N
    induction N with
    | zero => intro _; simpa using hinit
    | succ N ih =>
      intro hN
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact al_step d t B0 w pad a N (le_trans (al_nprod_mono _ _ _ _ hN) hcap) (hvalid N) _
        (ih (by omega))
  obtain ⟨_, h2, h3, h4⟩ := key _ le_rfl
  refine ⟨h2, ?_, h4⟩
  intro x hx
  exact ⟨(h3 x hx).1, fun v hv => le_trans ((h3 x hx).2 v hv) hterm⟩
end PEDS
namespace PEDS
theorem br_range_filter (s n : ℕ) :
    (List.range n).filter (fun i => decide (i < s)) = List.range (min s n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n < s
    · have h1 : min s (n + 1) = min s n + 1 := by omega
      have h2 : min s n = n := by omega
      rw [h1, List.range_succ, h2]; simp [h]
    · have h1 : min s (n + 1) = min s n := by omega
      rw [h1]; simp [h]
theorem br_rng_eq {α : Type} (bud : List α) (s : ℕ) (h : s ≤ bud.length) :
    rng bud s = List.range s := by
  unfold rng; rw [br_range_filter]; congr 1; omega
theorem br_foldl_pow (x a e : ℕ) :
    (List.range e).foldl (fun acc _ => acc * x) a = a * x ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [List.range_succ, List.foldl_append, ih]; simp [pow_succ, mul_assoc]
theorem br_powW {α : Type} (bud : List α) (x e : ℕ) (h : e ≤ bud.length) :
    powW bud x e = x ^ e := by
  unfold powW; rw [br_rng_eq bud e h, br_foldl_pow]; simp
theorem br_foldl_geom (D k : ℕ) :
    (List.range k).foldl (fun acc _ => acc * D + 1) 0 = ∑ i ∈ Finset.range k, D ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ']
    simp only [List.foldl_cons, List.foldl_nil, pow_succ, pow_zero]
    rw [Finset.sum_mul]
theorem br_geomW {α : Type} (bud : List α) (D r : ℕ) (h : r - 1 ≤ bud.length) :
    geomW bud D r = ∑ i ∈ Finset.range (r - 1), D ^ i := by
  unfold geomW; rw [br_rng_eq bud _ h, br_foldl_geom]
def br_Inv (N k : ℕ) (st : ℕ × ℕ) : Prop :=
  st.1 * st.1 ≤ N ∧ N < st.2 * st.2 ∧ st.1 < st.2 ∧ (st.2 - st.1 - 1) * 2 ^ k ≤ N
theorem br_inv_step (N k : ℕ) (st : ℕ × ℕ) (h : br_Inv N k st) : br_Inv N (k + 1) (isqStep N st) := by
  obtain ⟨lo, hi⟩ := st
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  unfold isqStep
  simp only
  set mid := (lo + hi) / 2 with hmid
  have hm1 : lo ≤ mid := by omega
  have hm2 : mid < hi := by omega
  split_ifs with hc
  · refine ⟨hc, h2, hm2, ?_⟩
    simp only
    have : (hi - mid - 1) * 2 ≤ hi - lo - 1 := by omega
    calc (hi - mid - 1) * 2 ^ (k + 1) = ((hi - mid - 1) * 2) * 2 ^ k := by ring
      _ ≤ (hi - lo - 1) * 2 ^ k := Nat.mul_le_mul_right _ this
      _ ≤ N := h4
  · push Not at hc
    have hlt : lo < mid := by
      rcases Nat.lt_or_ge lo mid with h | h
      · exact h
      · have : mid = lo := by omega
        rw [this] at hc; omega
    refine ⟨h1, hc, hlt, ?_⟩
    simp only
    have : (mid - lo - 1) * 2 ≤ hi - lo - 1 := by omega
    calc (mid - lo - 1) * 2 ^ (k + 1) = ((mid - lo - 1) * 2) * 2 ^ k := by ring
      _ ≤ (hi - lo - 1) * 2 ^ k := Nat.mul_le_mul_right _ this
      _ ≤ N := h4
theorem br_inv_iter (N k : ℕ) :
    br_Inv N k ((List.range k).foldl (fun st _ => isqStep N st) (0, N + 1)) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> nlinarith
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact br_inv_step N k _ ih
theorem br_isqW {α : Type} (bud : List α) (N : ℕ) (h : Nat.size N + 1 ≤ bud.length) :
    isqW bud N = Nat.sqrt N := by
  unfold isqW
  rw [br_rng_eq bud _ h]
  obtain ⟨h1, h2, h3, h4⟩ := br_inv_iter N (Nat.size N + 1)
  set st := (List.range (Nat.size N + 1)).foldl (fun st _ => isqStep N st) (0, N + 1)
  have hN : N < 2 ^ Nat.size N := Nat.lt_size_self N
  have hgap : st.2 - st.1 - 1 = 0 := by
    by_contra hne
    have : 2 ^ (Nat.size N + 1) ≤ (st.2 - st.1 - 1) * 2 ^ (Nat.size N + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have : 2 ^ Nat.size N ≤ 2 ^ (Nat.size N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hs : st.2 = st.1 + 1 := by omega
  rw [hs] at h2
  exact (Nat.eq_sqrt.mpr ⟨h1, h2⟩)
theorem br_size_mul (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  · exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
theorem br_two_pow_size_pred (L : ℕ) (hL : 1 ≤ L) : 2 ^ (Nat.size L - 1) ≤ L := by
  by_contra h
  push Not at h
  have := (Nat.size_le).mpr h
  have : 0 < Nat.size L := Nat.size_pos.mpr hL
  omega
theorem br_r_le (d B : ℕ) (h : 1024 * Nat.size d < Nat.size B) : 2 ^ jOf d B ≤ Nat.size B := by
  have hL : 1 ≤ Nat.size B := by omega
  have hj : jOf d B ≤ Nat.size (Nat.size B) - 1 := by
    unfold jOf
    have : 1 ≤ Nat.size (Nat.size B) := Nat.size_pos.mpr hL
    omega
  calc 2 ^ jOf d B ≤ 2 ^ (Nat.size (Nat.size B) - 1) := Nat.pow_le_pow_right (by norm_num) hj
    _ ≤ Nat.size B := br_two_pow_size_pred _ hL
theorem br_j_le (d B : ℕ) (h : 1024 * Nat.size d < Nat.size B) : jOf d B ≤ Nat.size B := by
  have := br_r_le d B h
  have : jOf d B < 2 ^ jOf d B := Nat.lt_two_pow_self
  omega
theorem br_m_le (d B : ℕ) (h : 1024 * Nat.size d < Nat.size B) : mOf d B ≤ Nat.size B := by
  unfold mOf
  have hr : 1 ≤ 2 ^ jOf d B := Nat.one_le_two_pow
  apply Nat.div_le_of_le_mul
  obtain ⟨r', hr'⟩ : ∃ r', 2 ^ jOf d B = r' + 1 := ⟨2 ^ jOf d B - 1, by omega⟩
  obtain ⟨L', hL'⟩ : ∃ L', Nat.size B = L' + 1 := ⟨Nat.size B - 1, by omega⟩
  rw [hr', hL']
  have : (r'+1)*(L'+1) = r'*L' + r' + L' + 1 := by ring
  omega
theorem bridge {α : Type} (bud : List α) (d t B0 : ℕ) (hd : 1 ≤ d)
    (hbud : Nat.size d + Nat.size B0 + 2 ≤ bud.length) (B : ℕ) (hB : B ≤ B0) :
    planW bud d B = plan0 d B ∧ DgW bud d B = Dg0 d B ∧ nextBW bud d B = nextB0 d B ∧
    (activeW bud d t B = true ↔ active0 d t B) ∧ (plan0 d B).2 - 1 ≤ bud.length ∧
    1 ≤ (plan0 d B).1 ∧ 1 ≤ (plan0 d B).2 := by
  have hsB : Nat.size B ≤ Nat.size B0 := Nat.size_le_size hB
  have hplan : planW bud d B = plan0 d B := by
    unfold planW plan0
    split_ifs with h
    · have hj := br_j_le d B h
      have hm := br_m_le d B h
      rw [br_powW bud 2 (jOf d B) (by omega)]
      have : (Nat.size B + 2 ^ jOf d B - 1) / 2 ^ jOf d B = mOf d B := rfl
      rw [this, br_powW bud 2 (mOf d B) (by omega)]
    · have := br_size_mul d B
      rw [br_isqW bud (d * B) (by omega)]
  have hr1 : (plan0 d B).2 - 1 ≤ bud.length := by
    unfold plan0
    split_ifs with h
    · have := br_r_le d B h; simp only; omega
    · simp only; omega
  have hDg : DgW bud d B = Dg0 d B := by unfold DgW Dg0; rw [hplan]
  have hnext : nextBW bud d B = nextB0 d B := by
    unfold nextBW nextB0
    rw [hplan, hDg, br_geomW bud _ _ hr1, br_powW bud _ _ hr1, br_powW bud _ _ hr1]
  refine ⟨hplan, hDg, hnext, ?_, hr1, ?_, ?_⟩
  · unfold activeW active0; rw [hnext]; simp
  · unfold plan0; split_ifs
    · exact Nat.one_le_two_pow
    · simp
  · unfold plan0; split_ifs
    · exact Nat.one_le_two_pow
    · simp
theorem bridge_seq {α : Type} (bud : List α) (d t B0 : ℕ) (hd : 1 ≤ d)
    (hbud : Nat.size d + Nat.size B0 + 2 ≤ bud.length) (i : ℕ) :
    bseqW bud d t B0 i = bseq d t B0 i ∧ nprodW bud d t B0 i = nprod d t B0 i := by
  have key : ∀ i, bseqW bud d t B0 i = bseq d t B0 i ∧ nprodW bud d t B0 i = nprod d t B0 i ∧
      bseq d t B0 i ≤ B0 := by
    intro i
    induction i with
    | zero => exact ⟨rfl, rfl, le_refl _⟩
    | succ i ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨_, hDg, hnext, hact, _⟩ := bridge bud d t B0 hd hbud _ h3
      simp only [bseqW, nprodW, bseq, nprod, bstepW, nchildW, h1, h2]
      by_cases ha : active0 d t (bseq d t B0 i)
      · have : activeW bud d t (bseq d t B0 i) = true := hact.mpr ha
        simp only [this, ha, if_true, hnext, hDg]
        exact ⟨by first | trivial | rfl, by first | trivial | rfl, le_trans (le_of_lt ha.2) h3⟩
      · have : activeW bud d t (bseq d t B0 i) = false := by
          cases h : activeW bud d t (bseq d t B0 i)
          · rfl
          · exact absurd (hact.mp h) ha
        simp only [this, ha, if_false, Bool.false_eq_true]
        exact ⟨by first | trivial | rfl, by first | trivial | rfl, h3⟩
  exact ⟨(key i).1, (key i).2.1⟩
theorem br_cnt_gen {α : Type} (bud : List α) (d t B0 n : ℕ) :
    (List.range n).foldl (fun st _ => (bstepW bud d t st.1, st.2 * nchildW bud d t st.1)) (B0, 1) =
      (bseqW bud d t B0 n, nprodW bud d t B0 n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    rfl
theorem cnt_eq {α : Type} (bud : List α) (d t B0 : ℕ) :
    cnt bud d t B0 = (bseqW bud d t B0 bud.length, nprodW bud d t B0 bud.length) := by
  unfold cnt; exact br_cnt_gen bud d t B0 _
end PEDS
namespace PEDS
open PolyEvalDS.LargeChar
theorem encNat_length (m : ℕ) : (encNat m).length = 2 * Nat.size m + 1 := by
  unfold encNat
  rw [List.length_append, List.length_flatMap]
  simp only [List.length_cons, List.length_nil, zero_add, List.map_const', List.sum_replicate,
    smul_eq_mul, Nat.size_eq_bits_len]
  omega
def io_bval : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * io_bval l
theorem io_bval_bits (m : ℕ) : io_bval m.bits = m := by
  induction m using Nat.binaryRec' with
  | zero => simp [io_bval]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    cases b <;> simp [io_bval, ih, Nat.bit]; ring
theorem io_fold_bits (l : List Bool) (c pw : ℕ) (acc : List ℕ) :
    (l.flatMap (fun b => [true, b])).foldl decStep (false, c, pw, acc) =
      (false, c + pw * io_bval l, pw * 2 ^ l.length, acc) := by
  induction l generalizing c pw with
  | nil => simp [io_bval]
  | cons b l ih =>
    rw [List.flatMap_cons, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, decStep, Bool.false_eq_true, if_false, if_true]
    rw [ih]
    cases b <;> simp [io_bval, pow_succ] <;> constructor <;> ring
theorem io_fold_encNat (m : ℕ) (acc : List ℕ) :
    (encNat m).foldl decStep (false, 0, 1, acc) = (false, 0, 1, m :: acc) := by
  unfold encNat
  rw [List.foldl_append, io_fold_bits, io_bval_bits]
  simp [decStep]
theorem io_fold_flatMap (L : List ℕ) (acc : List ℕ) :
    (L.flatMap encNat).foldl decStep (false, 0, 1, acc) = (false, 0, 1, L.reverse ++ acc) := by
  induction L generalizing acc with
  | nil => simp
  | cons m L ih =>
    rw [List.flatMap_cons, List.foldl_append, io_fold_encNat, ih]
    simp
theorem io_decode_flatMap (L : List ℕ) : decodeNats (L.flatMap encNat) = L := by
  unfold decodeNats
  rw [io_fold_flatMap]
  simp
theorem decode_inputWord (I : DSInstance) (a : Fin I.n → ℕ) :
    decodeNats (inputWord I a) = [I.p, I.n, I.d, I.B, I.t, I.aux] ++ List.ofFn a := by
  have : inputWord I a = ([I.p, I.n, I.d, I.B, I.t, I.aux] ++ List.ofFn a).flatMap encNat := by
    simp [inputWord, List.append_assoc]
  rw [this, io_decode_flatMap]
theorem io_ofFn_getD (n : ℕ) (x : List ℕ) (h : x.length = n) :
    List.ofFn (fun j : Fin n => x.getD j 0) = x := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD]
theorem outW_eq (I : DSInstance) (pts : List (List ℕ × ℕ)) (hlen : ∀ x ∈ pts, x.1.length = I.n) :
    outW pts = outputWord I (pts.map (fun x => fun j : Fin I.n => x.1.getD j 0))
      (linForm 0 (pts.map Prod.snd)) := by
  unfold outW outputWord encList
  congr 2
  · simp
  · rw [List.flatMap_map, List.flatMap_map]
    apply List.flatMap_congr
    intro x hx
    unfold encPtL encPoint encList
    rw [io_ofFn_getD I.n x.1 (hlen x hx)]
theorem io_linForm_varsBelow (cs : List ℕ) (i : ℕ) : (linForm i cs).VarsBelow (i + cs.length) := by
  induction cs generalizing i with
  | nil => simp [linForm, AF.VarsBelow]
  | cons c cs ih =>
    simp only [linForm, AF.VarsBelow, List.length_cons, true_and]
    refine ⟨by omega, ?_⟩
    have := ih (i + 1)
    rwa [show i + 1 + cs.length = i + (cs.length + 1) by omega] at this
theorem linForm_varsBelow (cs : List ℕ) : (linForm 0 cs).VarsBelow cs.length := by
  simpa using io_linForm_varsBelow cs 0
theorem io_linForm_eval {R : Type*} [CommSemiring R] (pts : List (List ℕ × ℕ)) (g : List ℕ → R)
    (pre : List (List ℕ)) :
    (linForm pre.length (pts.map Prod.snd)).eval (fun j => g ((pre ++ pts.map Prod.fst).getD j [])) =
      (pts.map (fun x => ((x.2 : ℕ) : R) * g x.1)).sum := by
  induction pts generalizing pre with
  | nil => simp [linForm, AF.eval]
  | cons x pts ih =>
    simp only [List.map_cons, linForm, AF.eval, List.sum_cons]
    have h1 : (pre ++ x.1 :: pts.map Prod.fst).getD pre.length [] = x.1 := by
      simp [List.getD_eq_getElem?_getD]
    have h2 := ih (pre ++ [x.1])
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
      List.append_assoc, List.cons_append, List.nil_append] at h2
    rw [h1, h2]
theorem linForm_eval {R : Type*} [CommSemiring R] (pts : List (List ℕ × ℕ)) (g : List ℕ → R) :
    (linForm 0 (pts.map Prod.snd)).eval (fun j => g ((pts.map Prod.fst).getD j [])) =
      (pts.map (fun x => ((x.2 : ℕ) : R) * g x.1)).sum := by
  simpa using io_linForm_eval pts g []
end PEDS
namespace PEDS
open PolyEvalDS.LargeChar
universe u
def en_sumF {V : Type} : List (AF V) → AF V
  | [] => .const 0
  | e :: es => .add e (en_sumF es)
theorem en_sumF_size {V : Type} (l : List (AF V)) :
    (en_sumF l).size = (l.map AF.size).sum + l.length + 1 := by
  induction l with
  | nil => simp [en_sumF, AF.size]
  | cons e l ih => simp [en_sumF, AF.size, ih]; ring
theorem en_sumF_eval {V : Type} {F : Type*} [Semiring F] (ρ : V → F) (l : List (AF V)) :
    (en_sumF l).eval ρ = (l.map (AF.eval ρ)).sum := by
  induction l with
  | nil => simp [en_sumF, AF.eval]
  | cons e l ih => simp [en_sumF, AF.eval, ih]
instance en_finite (I : DSInstance) : Finite (BoundedMonomial I) :=
  (Finsupp.finite_of_degree_le (σ := Fin I.n) I.d).to_subtype
noncomputable instance en_fintype (I : DSInstance) : Fintype (BoundedMonomial I) := Fintype.ofFinite _
noncomputable def en_term (I : DSInstance) (x : Fin I.n → Fin (I.t + 1)) (m : BoundedMonomial I) :
    AF (BoundedMonomial I) :=
  .mul (.var m) (.const (∏ i, ((x i : ℕ)) ^ (m.1 i)))
noncomputable def en_psi (I : DSInstance) (x : Fin I.n → Fin (I.t + 1)) : AF (BoundedMonomial I) :=
  en_sumF ((Finset.univ : Finset (BoundedMonomial I)).toList.map (en_term I x))
theorem en_card_le (I : DSInstance) :
    Fintype.card (BoundedMonomial I) ≤ (I.d + 1) ^ I.n := by
  have hinj : Function.Injective
      (fun m : BoundedMonomial I => fun i : Fin I.n => (⟨m.1 i, by
        have := Finsupp.le_degree i m.1
        have h2 := m.2
        omega⟩ : Fin (I.d + 1))) := by
    intro m₁ m₂ h
    apply Subtype.ext
    ext i
    have := congrFun h i
    simpa using congrArg Fin.val this
  have := Fintype.card_le_of_injective _ hinj
  simpa using this
theorem en_psi_size (I : DSInstance) (x : Fin I.n → Fin (I.t + 1)) :
    (en_psi I x).size = 4 * Fintype.card (BoundedMonomial I) + 1 := by
  unfold en_psi
  rw [en_sumF_size]
  have h : ((Finset.univ : Finset (BoundedMonomial I)).toList.map (en_term I x)).map AF.size =
      List.replicate (Finset.univ : Finset (BoundedMonomial I)).toList.length 3 := by
    rw [List.map_map]
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro b hb
    simp only [List.mem_map, Function.comp_apply] at hb
    obtain ⟨m, _, rfl⟩ := hb
    simp [en_term, AF.size]
  rw [h]
  simp [Finset.length_toList]
  ring
theorem encoding_circuits (I : DSInstance) (hd : I.d ≤ I.t) (hbig : 5 ≤ (I.t + 1) ^ I.n) :
    EncodingCircuits.{u} I 3 := by
  refine ⟨en_psi I, ?_, ?_⟩
  · simp only [en_psi_size, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul]
    have h1 := en_card_le I
    have h2 : (I.d + 1) ^ I.n ≤ (I.t + 1) ^ I.n := Nat.pow_le_pow_left (by omega) _
    set s := (I.t + 1) ^ I.n
    set M := Fintype.card (BoundedMonomial I)
    have hM : M ≤ s := le_trans h1 h2
    calc s * (4 * M + 1) ≤ s * (4 * s + 1) := by gcongr
      _ ≤ s * (s * s) := by gcongr; nlinarith
      _ = (s) ^ 3 := by ring
  · intro F _ _ f hf x
    unfold en_psi
    rw [en_sumF_eval, cellValue, MvPolynomial.eval_eq']
    rw [List.map_map]
    have hsum : ((Finset.univ : Finset (BoundedMonomial I)).toList.map
        ((AF.eval (fun m : BoundedMonomial I => MvPolynomial.coeff m.1 f)) ∘ en_term I x)).sum =
        ∑ m : BoundedMonomial I, MvPolynomial.coeff m.1 f * ((∏ i, ((x i : ℕ)) ^ (m.1 i) : ℕ) : F) := by
      rw [← Finset.sum_map_toList]
      rfl
    rw [hsum]
    have hg : ∀ m : Fin I.n →₀ ℕ, MvPolynomial.coeff m f * ((∏ i, ((x i : ℕ)) ^ (m i) : ℕ) : F) =
        MvPolynomial.coeff m f * ∏ i, (algebraMap (ZMod I.p) F (((x i : ℕ) : ZMod I.p))) ^ (m i) := by
      intro m
      congr 1
      push_cast
      simp
    simp_rw [hg]
    have hmap := Finset.sum_map (Finset.univ : Finset (BoundedMonomial I)) (Function.Embedding.subtype _)
      (fun m => MvPolynomial.coeff m f * ∏ i, (algebraMap (ZMod I.p) F (((x i : ℕ) : ZMod I.p))) ^ (m i))
    simp only [Function.Embedding.coe_subtype] at hmap
    rw [← hmap]
    symm
    apply Finset.sum_subset
    · intro m hm
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
      have h := MvPolynomial.le_totalDegree hm
      refine ⟨⟨m, ?_⟩, rfl⟩
      have : m.degree = m.sum fun _ e => e := rfl
      omega
    · intro m _ hm
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
theorem size_clause : ∀ δ : ℝ, 0 < δ → ∃ d₁ : ℕ, ∀ (d n : ℕ) (ε : ℝ), d₁ ≤ d → 1 ≤ n → 0 < ε →
    ε ≤ 1 / 2 → (((⌊(4 + 4 * ε) * (d : ℝ)⌋₊ + 1 : ℕ) : ℝ) ^ n) ≤ (d : ℝ) ^ ((1 + δ) * (n : ℝ)) := by
  intro δ hδ
  refine ⟨⌈(7 : ℝ) ^ (1 / δ)⌉₊ + 1, ?_⟩
  intro d n ε hd hn hε hε2
  have hd1 : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := by omega
    exact_mod_cast this
  have hdpos : (0 : ℝ) < d := by linarith
  have h7 : (7 : ℝ) ^ (1 / δ) ≤ d := by
    have h1 := Nat.le_ceil ((7 : ℝ) ^ (1 / δ))
    have h2 : ((⌈(7 : ℝ) ^ (1 / δ)⌉₊ + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd
    push_cast at h2
    linarith
  have hpow : (7 : ℝ) ≤ (d : ℝ) ^ δ := by
    have := Real.rpow_le_rpow (by positivity) h7 hδ.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one] at this
  have hfl : (((⌊(4 + 4 * ε) * (d : ℝ)⌋₊ + 1 : ℕ) : ℝ)) ≤ (d : ℝ) ^ (1 + δ) := by
    push_cast
    have h1 := Nat.floor_le (show (0 : ℝ) ≤ (4 + 4 * ε) * d by positivity)
    rw [Real.rpow_add hdpos, Real.rpow_one]
    nlinarith
  calc (((⌊(4 + 4 * ε) * (d : ℝ)⌋₊ + 1 : ℕ) : ℝ) ^ n) ≤ ((d : ℝ) ^ (1 + δ)) ^ n :=
        pow_le_pow_left₀ (by positivity) hfl n
    _ = (d : ℝ) ^ ((1 + δ) * (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdpos.le]
end PEDS
namespace PEDS
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
theorem pa_enc_nat (n : ℕ) : (enc n).length = Nat.size n := Nat.size_eq_bits_len n
theorem pa_enc_pair {α β : Type} [Coding α] [Coding β] (a : α × β) :
    (enc a).length = 2 * (enc a.1).length + 1 + (enc a.2).length := encodePair_length _ _ _
theorem pa_enc_fst {α β : Type} [Coding α] [Coding β] (a : α × β) :
    (enc a.1).length ≤ (enc a).length := by rw [pa_enc_pair]; omega
theorem pa_enc_snd {α β : Type} [Coding α] [Coding β] (a : α × β) :
    (enc a.2).length ≤ (enc a).length := by rw [pa_enc_pair]; omega
theorem pa_enc_list_length {α : Type} [Coding α] (l : List α) : l.length ≤ (enc l).length :=
  EncodedList.length_le enc l
theorem pa_enc_list_le {α : Type} [Coding α] (l : List α) (S : ℕ)
    (h : ∀ v ∈ l, (enc v).length ≤ S) : (enc l).length ≤ l.length * (2 * S + 1) :=
  EncodedList.length_bound enc l S h
theorem pa_size_mul (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
theorem pa_size_add (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  rw [pow_succ, pow_add]
  have h1 : 1 ≤ 2 ^ a.size := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ b.size := Nat.one_le_two_pow
  nlinarith
theorem pa_size_succ (q : ℕ) : Nat.size (q + 1) ≤ Nat.size q + 1 := by
  have := pa_size_add q 1
  have h1 : Nat.size 1 = 1 := Nat.size_one
  rw [Nat.size_le]
  have := Nat.lt_size_self q
  rw [pow_succ]; omega
theorem pa_md_pos (q : ℕ) : 0 < md q := by unfold md; split_ifs <;> omega
theorem pa_size_lt_md {r q : ℕ} (h : r < md q) : Nat.size r ≤ Nat.size q + 1 := by
  have h1 : r ≤ q + 1 := by unfold md at h; split_ifs at h <;> omega
  exact (Nat.size_le_size h1).trans (pa_size_succ q)
theorem pa_foldl_lt {β : Type} (l : List β) (f : ℕ → β → ℕ) (M acc : ℕ) (hacc : acc < M)
    (hf : ∀ s b, f s b < M) : l.foldl f acc < M := by
  induction l generalizing acc with
  | nil => simpa using hacc
  | cons b l ih => exact ih _ (hf _ _)
theorem pa_mod_lt (a q : ℕ) : a % md q < md q := Nat.mod_lt _ (pa_md_pos q)
theorem pa_rng_length {α : Type} (bud : List α) (s : ℕ) : (rng bud s).length ≤ bud.length := by
  unfold rng
  exact (List.length_filter_le _ _).trans (by simp)
theorem pa_foldl_inv {α β γ : Type} [Coding α] [Coding β] [Coding γ]
    {op : α → γ → β → γ} {xs : α → List β} {g0 : α → γ}
    (hop : Poly (fun p : α × (γ × β) => op p.1 p.2.1 p.2.2))
    (hxs : Poly xs) (hg : Poly g0)
    (I : α → ℕ → γ → Prop) (h0 : ∀ a, I a 0 (g0 a))
    (hstep : ∀ a k g b, I a k g → b ∈ xs a → I a (k + 1) (op a g b))
    (B : Polynomial ℕ)
    (hB : ∀ a k g, I a k g → k ≤ (xs a).length → (enc g).length ≤ B.eval (enc a).length) :
    Poly (fun a => (xs a).foldl (op a) (g0 a)) := by
  apply FptBridge.poly_foldl hop hxs hg B
  intro a pre suf hps
  have key : ∀ (l : List β) (g : γ) (k : ℕ), (∀ b ∈ l, b ∈ xs a) → I a k g →
      I a (k + l.length) (l.foldl (op a) g) := by
    intro l
    induction l with
    | nil => intro g k _ h; simpa using h
    | cons b l ih =>
      intro g k hl h
      simp only [List.foldl_cons, List.length_cons]
      have := ih (op a g b) (k + 1) (fun b' hb' => hl b' (by simp [hb']))
        (hstep a k g b h (hl b (by simp)))
      rwa [show k + 1 + l.length = k + (l.length + 1) by omega] at this
  apply hB a pre.length
  · simpa using key pre (g0 a) 0 (fun b hb => by rw [hps]; exact List.mem_append_left _ hb) (h0 a)
  · rw [hps]; simp
theorem pa_div_base : Poly (fun x : ℕ × ℕ => x.1 / x.2) := Poly.of_program PolyProgram.natDiv
theorem pa_mod_base : Poly (fun x : ℕ × ℕ => x.1 % x.2) := Poly.of_program PolyProgram.natMod
theorem pa_size_base : Poly (fun x : ℕ => Nat.size x) := Poly.of_program PolyProgram.natSize
theorem pa_bits_base : Poly (fun x : ℕ => Nat.bits x) := Poly.of_program PolyProgram.natAsList
theorem pa_reverse_bool : Poly (fun x : List Bool => x.reverse) :=
  Poly.of_program (PolyProgram.listReverse enc false)
@[fun_prop] theorem pa_nat_div {α : Type} [Coding α] {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x / b x) := Poly.comp pa_div_base (Poly.pair ha hb)
@[fun_prop] theorem pa_nat_mod {α : Type} [Coding α] {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x % b x) := Poly.comp pa_mod_base (Poly.pair ha hb)
@[fun_prop] theorem pa_nat_size {α : Type} [Coding α] {a : α → ℕ} (ha : Poly a) :
    Poly (fun x => Nat.size (a x)) := Poly.comp pa_size_base ha
@[fun_prop] theorem pa_nat_bits {α : Type} [Coding α] {a : α → ℕ} (ha : Poly a) :
    Poly (fun x => Nat.bits (a x)) := Poly.comp pa_bits_base ha
@[fun_prop] theorem pa_rev_bool {α : Type} [Coding α] {a : α → List Bool} (ha : Poly a) :
    Poly (fun x => (a x).reverse) := Poly.comp pa_reverse_bool ha
theorem pa_min_base : Poly (fun x : ℕ × ℕ => min x.1 x.2) := by
  have : (fun x : ℕ × ℕ => min x.1 x.2) = fun x => if x.1 ≤ x.2 then x.1 else x.2 := by
    funext x; exact min_def _ _
  rw [this]; fun_prop
@[fun_prop] theorem pa_nat_min {α : Type} [Coding α] {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => min (a x) (b x)) := Poly.comp pa_min_base (Poly.pair ha hb)
theorem poly_md : Automatic.Poly md := by
  unfold md; fun_prop
@[fun_prop] theorem pa_md {α : Type} [Coding α] {q : α → ℕ} (h : Poly q) : Poly (fun x => md (q x)) :=
  Poly.comp poly_md h
theorem pa_rng_gen {α : Type} [Coding α] [Inhabited α] : Poly (fun x : List α × ℕ => rng x.1 x.2) := by
  unfold rng
  exact Poly.list_filter (f := fun (x : List α × ℕ) (i : ℕ) => decide (i < x.2)) (by fun_prop)
    (Poly.comp (f := fun xs : List α => List.range xs.length) Poly.list_indices Poly.fst)
theorem poly_rngB : Automatic.Poly (fun x : List Bool × ℕ => rng x.1 x.2) := pa_rng_gen
theorem poly_rngU : Automatic.Poly (fun x : List Unit × ℕ => rng x.1 x.2) := pa_rng_gen
@[fun_prop] theorem pa_rng {β α : Type} [Coding β] [Coding α] [Inhabited α] {bud : β → List α}
    {s : β → ℕ} (h1 : Poly bud) (h2 : Poly s) : Poly (fun x => rng (bud x) (s x)) :=
  Poly.comp (f := fun p : List α × ℕ => rng p.1 p.2) pa_rng_gen (Poly.pair h1 h2)
theorem pa_powW_base {α : Type} [Coding α] [Inhabited α] :
    Poly (fun p : List α × ℕ × ℕ => powW p.1 p.2.1 p.2.2) := by
  unfold powW
  refine FptBridge.poly_foldl_grow (op := fun (p : List α × ℕ × ℕ) acc (_ : ℕ) => acc * p.2.1)
    (xs := fun p => rng p.1 p.2.2) (g0 := fun _ => 1) (by fun_prop) (by fun_prop) (by fun_prop)
    0 Polynomial.X ?_
  intro a g b
  have h1 := pa_size_mul g a.2.1
  have h2 : (enc a.2.1).length ≤ (enc a).length := (pa_enc_fst a.2).trans (pa_enc_snd a)
  rw [pa_enc_nat] at h2
  simp only [Polynomial.eval_X, pa_enc_nat]
  omega
@[fun_prop] theorem pa_powW {β α : Type} [Coding β] [Coding α] [Inhabited α] {bud : β → List α}
    {x e : β → ℕ} (h1 : Poly bud) (h2 : Poly x) (h3 : Poly e) :
    Poly (fun y => powW (bud y) (x y) (e y)) :=
  Poly.comp (f := fun p : List α × ℕ × ℕ => powW p.1 p.2.1 p.2.2) pa_powW_base
    (Poly.pair h1 (Poly.pair h2 h3))
theorem pa_geomW_base {α : Type} [Coding α] [Inhabited α] :
    Poly (fun p : List α × ℕ × ℕ => geomW p.1 p.2.1 p.2.2) := by
  unfold geomW
  refine FptBridge.poly_foldl_grow (op := fun (p : List α × ℕ × ℕ) acc (_ : ℕ) => acc * p.2.1 + 1)
    (xs := fun p => rng p.1 (p.2.2 - 1)) (g0 := fun _ => 0) (by fun_prop) (by fun_prop) (by fun_prop)
    0 (Polynomial.X + 2) ?_
  intro a g b
  have h1 := pa_size_mul g a.2.1
  have h3 := pa_size_add (g * a.2.1) 1
  have h4 : Nat.size 1 = 1 := Nat.size_one
  have h2 : (enc a.2.1).length ≤ (enc a).length := (pa_enc_fst a.2).trans (pa_enc_snd a)
  rw [pa_enc_nat] at h2
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, pa_enc_nat]
  omega
@[fun_prop] theorem pa_geomW {β α : Type} [Coding β] [Coding α] [Inhabited α] {bud : β → List α}
    {x e : β → ℕ} (h1 : Poly bud) (h2 : Poly x) (h3 : Poly e) :
    Poly (fun y => geomW (bud y) (x y) (e y)) :=
  Poly.comp (f := fun p : List α × ℕ × ℕ => geomW p.1 p.2.1 p.2.2) pa_geomW_base
    (Poly.pair h1 (Poly.pair h2 h3))
theorem pa_isqStep_base : Poly (fun p : ℕ × (ℕ × ℕ) => isqStep p.1 p.2) := by
  unfold isqStep; fun_prop
theorem pa_isqStep_le (N : ℕ) (st : ℕ × ℕ) (h1 : st.1 ≤ N + 1) (h2 : st.2 ≤ N + 1) :
    (isqStep N st).1 ≤ N + 1 ∧ (isqStep N st).2 ≤ N + 1 := by
  unfold isqStep
  split_ifs <;> simp only <;> omega
theorem pa_isqW_base {α : Type} [Coding α] [Inhabited α] :
    Poly (fun p : List α × ℕ => isqW p.1 p.2) := by
  unfold isqW
  have h : Poly (fun p : List α × ℕ =>
      (rng p.1 (Nat.size p.2 + 1)).foldl (fun st _ => isqStep p.2 st) (0, p.2 + 1)) := by
    refine pa_foldl_inv (op := fun (p : List α × ℕ) st (_ : ℕ) => isqStep p.2 st)
      (xs := fun p => rng p.1 (Nat.size p.2 + 1)) (g0 := fun p => (0, p.2 + 1))
      (Poly.comp pa_isqStep_base (Poly.pair (Poly.comp Poly.snd Poly.fst) (Poly.comp Poly.fst Poly.snd)))
      (by fun_prop) (by fun_prop)
      (fun p _ st => st.1 ≤ p.2 + 1 ∧ st.2 ≤ p.2 + 1)
      (fun p => by simp)
      (fun p k st b h _ => pa_isqStep_le p.2 st h.1 h.2)
      (3 * Polynomial.X + 4) ?_
    intro a k st hI _
    have e1 := Nat.size_le_size hI.1
    have e2 := Nat.size_le_size hI.2
    have e3 := pa_size_succ a.2
    have h2 := pa_enc_snd a
    rw [pa_enc_nat] at h2
    rw [pa_enc_pair, pa_enc_nat, pa_enc_nat]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  exact Poly.comp Poly.fst h
@[fun_prop] theorem pa_isqW {β α : Type} [Coding β] [Coding α] [Inhabited α] {bud : β → List α}
    {x : β → ℕ} (h1 : Poly bud) (h2 : Poly x) :
    Poly (fun y => isqW (bud y) (x y)) :=
  Poly.comp (f := fun p : List α × ℕ => isqW p.1 p.2) pa_isqW_base (Poly.pair h1 h2)
@[fun_prop] theorem pa_jOf {β : Type} [Coding β] {d B : β → ℕ} (h1 : Poly d) (h2 : Poly B) :
    Poly (fun y => jOf (d y) (B y)) := by
  unfold jOf; fun_prop
theorem poly_planW : Automatic.Poly (fun x : List Bool × ℕ × ℕ => planW x.1 x.2.1 x.2.2) := by
  unfold planW; fun_prop
@[fun_prop] theorem pa_planW {β : Type} [Coding β] {bud : β → List Bool} {d B : β → ℕ}
    (h0 : Poly bud) (h1 : Poly d) (h2 : Poly B) : Poly (fun y => planW (bud y) (d y) (B y)) :=
  Poly.comp (f := fun x : List Bool × ℕ × ℕ => planW x.1 x.2.1 x.2.2) poly_planW
    (Poly.pair h0 (Poly.pair h1 h2))
theorem poly_DgW : Automatic.Poly (fun x : List Bool × ℕ × ℕ => DgW x.1 x.2.1 x.2.2) := by
  unfold DgW; fun_prop
attribute [local irreducible] DgW in
@[fun_prop] theorem pa_DgW {β : Type} [Coding β] {bud : β → List Bool} {d B : β → ℕ}
    (h0 : Poly bud) (h1 : Poly d) (h2 : Poly B) : Poly (fun y => DgW (bud y) (d y) (B y)) :=
  Poly.comp (f := fun x : List Bool × ℕ × ℕ => DgW x.1 x.2.1 x.2.2) poly_DgW
    (Poly.pair h0 (Poly.pair h1 h2))
theorem poly_nextBW : Automatic.Poly (fun x : List Bool × ℕ × ℕ => nextBW x.1 x.2.1 x.2.2) := by
  unfold nextBW; fun_prop
attribute [local irreducible] nextBW in
@[fun_prop] theorem pa_nextBW {β : Type} [Coding β] {bud : β → List Bool} {d B : β → ℕ}
    (h0 : Poly bud) (h1 : Poly d) (h2 : Poly B) : Poly (fun y => nextBW (bud y) (d y) (B y)) :=
  Poly.comp (f := fun x : List Bool × ℕ × ℕ => nextBW x.1 x.2.1 x.2.2) poly_nextBW
    (Poly.pair h0 (Poly.pair h1 h2))
theorem poly_activeW :
    Automatic.Poly (fun x : List Bool × ℕ × ℕ × ℕ => activeW x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold activeW; fun_prop
attribute [local irreducible] activeW in
@[fun_prop] theorem pa_activeW {β : Type} [Coding β] {bud : β → List Bool} {d t B : β → ℕ}
    (h0 : Poly bud) (h1 : Poly d) (h2 : Poly t) (h3 : Poly B) :
    Poly (fun y => activeW (bud y) (d y) (t y) (B y)) :=
  Poly.comp (f := fun x : List Bool × ℕ × ℕ × ℕ => activeW x.1 x.2.1 x.2.2.1 x.2.2.2) poly_activeW
    (Poly.pair h0 (Poly.pair h1 (Poly.pair h2 h3)))
theorem poly_nchildW :
    Automatic.Poly (fun x : List Bool × ℕ × ℕ × ℕ => nchildW x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold nchildW; fun_prop
attribute [local irreducible] nchildW in
@[fun_prop] theorem pa_nchildW {β : Type} [Coding β] {bud : β → List Bool} {d t B : β → ℕ}
    (h0 : Poly bud) (h1 : Poly d) (h2 : Poly t) (h3 : Poly B) :
    Poly (fun y => nchildW (bud y) (d y) (t y) (B y)) :=
  Poly.comp (f := fun x : List Bool × ℕ × ℕ × ℕ => nchildW x.1 x.2.1 x.2.2.1 x.2.2.2) poly_nchildW
    (Poly.pair h0 (Poly.pair h1 (Poly.pair h2 h3)))
theorem poly_bstepW :
    Automatic.Poly (fun x : List Bool × ℕ × ℕ × ℕ => bstepW x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold bstepW; fun_prop
attribute [local irreducible] bstepW in
@[fun_prop] theorem pa_bstepW {β : Type} [Coding β] {bud : β → List Bool} {d t B : β → ℕ}
    (h0 : Poly bud) (h1 : Poly d) (h2 : Poly t) (h3 : Poly B) :
    Poly (fun y => bstepW (bud y) (d y) (t y) (B y)) :=
  Poly.comp (f := fun x : List Bool × ℕ × ℕ × ℕ => bstepW x.1 x.2.1 x.2.2.1 x.2.2.2) poly_bstepW
    (Poly.pair h0 (Poly.pair h1 (Poly.pair h2 h3)))
theorem pa_digits_fold :
    Poly (fun x : List Bool × ℕ × ℕ × ℕ =>
      (rng x.1 (x.2.2.1 - 1)).foldl (fun st _ => (st.1 / x.2.1, st.1 % x.2.1 :: st.2))
        (x.2.2.2, ([] : List ℕ))) := by
  refine pa_foldl_inv (op := fun (x : List Bool × ℕ × ℕ × ℕ) (st : ℕ × List ℕ) (_ : ℕ) =>
      (st.1 / x.2.1, st.1 % x.2.1 :: st.2))
    (xs := fun x => rng x.1 (x.2.2.1 - 1)) (g0 := fun x => (x.2.2.2, ([] : List ℕ)))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun x k st => st.1 ≤ x.2.2.2 ∧ (∀ y ∈ st.2, y ≤ x.2.2.2) ∧ st.2.length = k)
    (fun x => by simp)
    (fun x k st b h _ => by
      refine ⟨(Nat.div_le_self _ _).trans h.1, ?_, by simp [h.2.2]⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact (Nat.mod_le _ _).trans h.1
      · exact h.2.1 y hy)
    (Polynomial.X * (2 * Polynomial.X + 1) + 2 * Polynomial.X + 1) ?_
  intro x k st hI hk
  set n := (enc x).length
  have ha : Nat.size x.2.2.2 ≤ n := by
    have := (pa_enc_snd x.2.2).trans ((pa_enc_snd x.2).trans (pa_enc_snd x))
    rwa [pa_enc_nat] at this
  have hb : x.1.length ≤ n := (pa_enc_list_length x.1).trans (pa_enc_fst x)
  have hk' : k ≤ n := hk.trans ((pa_rng_length _ _).trans hb)
  have h1 : Nat.size st.1 ≤ n := (Nat.size_le_size hI.1).trans ha
  have h2 : (enc st.2).length ≤ st.2.length * (2 * n + 1) :=
    pa_enc_list_le st.2 n (fun v hv => by rw [pa_enc_nat]; exact (Nat.size_le_size (hI.2.1 v hv)).trans ha)
  rw [hI.2.2] at h2
  have h3 : k * (2 * n + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul_right _ hk'
  rw [pa_enc_pair, pa_enc_nat]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  omega
theorem poly_digitsW :
    Automatic.Poly (fun x : List Bool × ℕ × ℕ × ℕ => digitsW x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold digitsW
  exact Poly.comp Poly.list_cons (Poly.pair (Poly.comp Poly.fst pa_digits_fold)
    (Poly.comp Poly.snd pa_digits_fold))
@[fun_prop] theorem pa_digitsW {γ : Type} [Coding γ] {bud : γ → List Bool} {β r a : γ → ℕ}
    (h0 : Poly bud) (h1 : Poly β) (h2 : Poly r) (h3 : Poly a) :
    Poly (fun y => digitsW (bud y) (β y) (r y) (a y)) :=
  Poly.comp (f := fun x : List Bool × ℕ × ℕ × ℕ => digitsW x.1 x.2.1 x.2.2.1 x.2.2.2) poly_digitsW
    (Poly.pair h0 (Poly.pair h1 (Poly.pair h2 h3)))
theorem poly_horner : Automatic.Poly (fun x : ℕ × List ℕ => horner x.1 x.2) := by
  unfold horner
  refine FptBridge.poly_foldl_grow (op := fun (x : ℕ × List ℕ) acc y => acc * x.1 + y)
    (xs := fun x => x.2) (g0 := fun _ => 0) (by fun_prop) (by fun_prop) (by fun_prop)
    1 Polynomial.X ?_
  intro a g b
  have h1 := pa_size_mul g a.1
  have h3 := pa_size_add (g * a.1) b
  have h2 := pa_enc_fst a
  rw [pa_enc_nat] at h2
  simp only [Polynomial.eval_X, pa_enc_nat]
  omega
@[fun_prop] theorem pa_horner {γ : Type} [Coding γ] {k : γ → ℕ} {ds : γ → List ℕ}
    (h0 : Poly k) (h1 : Poly ds) : Poly (fun y => horner (k y) (ds y)) :=
  Poly.comp (f := fun x : ℕ × List ℕ => horner x.1 x.2) poly_horner (Poly.pair h0 h1)
theorem pa_prodM_base : Poly (fun p : ℕ × List ℕ => prodM (md p.1) p.2) := by
  unfold prodM
  refine FptBridge.poly_foldl (op := fun (p : ℕ × List ℕ) s x => s * x % md p.1)
    (xs := fun p => p.2) (g0 := fun p => 1 % md p.1) (by fun_prop) (by fun_prop) (by fun_prop)
    (Polynomial.X + 1) ?_
  intro a pre suf _
  have h := pa_foldl_lt pre (fun s x => s * x % md a.1) (md a.1) _ (pa_mod_lt 1 a.1)
    (fun _ _ => pa_mod_lt _ _)
  have h1 := pa_size_lt_md h
  have h2 := pa_enc_fst a
  rw [pa_enc_nat] at h2
  rw [pa_enc_nat]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  omega
theorem pa_prodM {γ : Type} [Coding γ] {q : γ → ℕ} {xs : γ → List ℕ} (h1 : Poly q)
    (h2 : Poly xs) : Poly (fun x => prodM (md (q x)) (xs x)) :=
  Poly.comp (f := fun p : ℕ × List ℕ => prodM (md p.1) p.2) pa_prodM_base (Poly.pair h1 h2)
theorem pa_powM_base : Poly (fun p : ℕ × ℕ × ℕ => powM (md p.1) p.2.1 p.2.2) := by
  unfold powM
  refine FptBridge.poly_foldl (op := fun (p : ℕ × ℕ × ℕ) acc (b : Bool) =>
      if b then acc * acc % md p.1 * p.2.1 % md p.1 else acc * acc % md p.1)
    (xs := fun p => (Nat.bits p.2.2).reverse) (g0 := fun p => 1 % md p.1) (by fun_prop)
    (by fun_prop) (by fun_prop) (Polynomial.X + 1) ?_
  intro a pre suf _
  have h := pa_foldl_lt pre (fun acc (b : Bool) =>
      if b then acc * acc % md a.1 * a.2.1 % md a.1 else acc * acc % md a.1) (md a.1) _
    (pa_mod_lt 1 a.1) (fun _ b => by cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> exact pa_mod_lt _ _)
  have h1 := pa_size_lt_md h
  have h2 := pa_enc_fst a
  rw [pa_enc_nat] at h2
  rw [pa_enc_nat]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  omega
theorem pa_powM {γ : Type} [Coding γ] {q x e : γ → ℕ} (h1 : Poly q) (h2 : Poly x) (h3 : Poly e) :
    Poly (fun y => powM (md (q y)) (x y) (e y)) :=
  Poly.comp (f := fun p : ℕ × ℕ × ℕ => powM (md p.1) p.2.1 p.2.2) pa_powM_base
    (Poly.pair h1 (Poly.pair h2 h3))
@[fun_prop] theorem pa_subM {γ : Type} [Coding γ] {q a b : γ → ℕ} (h1 : Poly q) (h2 : Poly a)
    (h3 : Poly b) : Poly (fun y => subM (q y) (a y) (b y)) := by
  unfold subM; fun_prop
theorem poly_coefW :
    Automatic.Poly (fun x : List Unit × ℕ × ℕ × ℕ × ℕ =>
      coefW x.1 (md x.2.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold coefW
  have hl : Poly (fun x : List Unit × ℕ × ℕ × ℕ × ℕ =>
      (rng x.1 (x.2.2.2.1 + 1)).filter (fun l => decide (l ≠ x.2.2.2.2))) := by
    have : ∀ a b : ℕ, decide (a ≠ b) = !decide (a = b) := fun a b => by simp
    simp only [this]
    exact Poly.list_filter (f := fun (x : List Unit × ℕ × ℕ × ℕ × ℕ) (l : ℕ) => !decide (l = x.2.2.2.2))
      (by fun_prop) (by fun_prop)
  have hq : Poly (fun x : List Unit × ℕ × ℕ × ℕ × ℕ => x.2.1) := by fun_prop
  have hA := pa_prodM hq (Poly.list_map (f := fun (x : List Unit × ℕ × ℕ × ℕ × ℕ) (l : ℕ) =>
    subM (md x.2.1) x.2.2.1 l) (by fun_prop) hl)
  have hB := pa_prodM hq (Poly.list_map (f := fun (x : List Unit × ℕ × ℕ × ℕ × ℕ) (l : ℕ) =>
    subM (md x.2.1) x.2.2.2.2 l) (by fun_prop) hl)
  have hC := pa_powM hq hB (show Poly (fun x : List Unit × ℕ × ℕ × ℕ × ℕ => md x.2.1 - 2) by fun_prop)
  exact pa_nat_mod (Poly.comp Poly.nat_mul (Poly.pair hA hC)) (pa_md hq)
theorem pa_coefW {γ : Type} [Coding γ] {bud : γ → List Unit} {q β D k : γ → ℕ}
    (h0 : Poly bud) (h1 : Poly q) (h2 : Poly β) (h3 : Poly D) (h4 : Poly k) :
    Poly (fun y => coefW (bud y) (md (q y)) (β y) (D y) (k y)) :=
  Poly.comp (f := fun x : List Unit × ℕ × ℕ × ℕ × ℕ => coefW x.1 (md x.2.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    poly_coefW (Poly.pair h0 (Poly.pair h1 (Poly.pair h2 (Poly.pair h3 h4))))
theorem poly_encNat : Automatic.Poly PolyEvalDS.LargeChar.encNat := by
  unfold PolyEvalDS.LargeChar.encNat
  have h : Poly (fun m : ℕ => (Nat.bits m).flatMap (fun b => [true, b])) :=
    Poly.list_flatMap (f := fun (_ : ℕ) (b : Bool) => [true, b]) (by fun_prop) (by fun_prop)
  exact Poly.comp Poly.list_append (Poly.pair h (Automatic.Poly.const _))
@[fun_prop] theorem pa_encNat {γ : Type} [Coding γ] {m : γ → ℕ} (h : Poly m) :
    Poly (fun y => PolyEvalDS.LargeChar.encNat (m y)) := Poly.comp poly_encNat h
end PEDS
namespace PEDS
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
theorem pb_bound {α β : Type} [Coding α] [Coding β] {f : α → β} (h : Poly f) :
    ∃ P : Polynomial ℕ, ∀ a, (enc (f a)).length ≤ P.eval (enc a).length :=
  ⟨h.program.sizeBound, fun a => h.program.length_bound a⟩
theorem pb_enc_nat (x : ℕ) : (enc x).length = x.size := Nat.size_eq_bits_len x
theorem pb_enc_pair {β γ : Type} [Coding β] [Coding γ] (x : β × γ) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length :=
  encodePair_length _ _ x
theorem pb_enc_list_le {β : Type} [Coding β] (l : List β) (S : ℕ)
    (h : ∀ v ∈ l, (enc v).length ≤ S) : (enc l).length ≤ l.length * (2 * S + 1) :=
  EncodedList.length_bound enc l S h
theorem pb_enc_list_length {β : Type} [Coding β] (l : List β) : l.length ≤ (enc l).length :=
  EncodedList.length_le enc l
theorem pb_enc_list_mem {β : Type} [Coding β] (l : List β) (v : β) (h : v ∈ l) :
    (enc v).length ≤ (enc l).length :=
  EncodedList.member_length enc l v h
@[fun_prop] theorem pb_append {α β : Type} [Coding α] [Coding β] [Inhabited β] {f g : α → List β}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => f x ++ g x) :=
  Poly.comp Poly.list_append (Poly.pair hf hg)
@[fun_prop] theorem pb_cons {α β : Type} [Coding α] [Coding β] {f : α → β} {g : α → List β}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => f x :: g x) :=
  Poly.comp Poly.list_cons (Poly.pair hf hg)
@[fun_prop] theorem pb_encNat {α : Type} [Coding α] {f : α → ℕ} (h : Poly f) :
    Poly (fun x => PolyEvalDS.LargeChar.encNat (f x)) := Poly.comp poly_encNat h
@[fun_prop] theorem pb_mod_base : Poly (fun x : ℕ × ℕ => x.1 % x.2) := Poly.of_program PolyProgram.natMod
@[fun_prop] theorem pb_div_base : Poly (fun x : ℕ × ℕ => x.1 / x.2) := Poly.of_program PolyProgram.natDiv
theorem pb_foldl_inv {α β γ : Type} [Coding α] [Coding β] [Coding γ]
    {op : α → γ → β → γ} {xs : α → List β} {g0 : α → γ}
    (hop : Poly (fun p : α × (γ × β) => op p.1 p.2.1 p.2.2))
    (hxs : Poly xs) (hg : Poly g0)
    (I : α → ℕ → γ → Prop) (h0 : ∀ a, I a 0 (g0 a))
    (hstep : ∀ a k g b, I a k g → b ∈ xs a → I a (k + 1) (op a g b))
    (B : Polynomial ℕ)
    (hB : ∀ a k g, I a k g → k ≤ (xs a).length → (enc g).length ≤ B.eval (enc a).length) :
    Poly (fun a => (xs a).foldl (op a) (g0 a)) := by
  apply FptBridge.poly_foldl hop hxs hg B
  intro a pre suf hps
  have key : ∀ (l : List β) (g : γ) (k : ℕ), (∀ b ∈ l, b ∈ xs a) → I a k g →
      I a (k + l.length) (l.foldl (op a) g) := by
    intro l
    induction l with
    | nil => intro g k _ h; simpa using h
    | cons b l ih =>
      intro g k hl h
      simp only [List.foldl_cons, List.length_cons]
      have := ih (op a g b) (k + 1) (fun b' hb' => hl b' (by simp [hb']))
        (hstep a k g b h (hl b (by simp)))
      rwa [show k + 1 + l.length = k + (l.length + 1) by omega] at this
  apply hB a pre.length
  · simpa using key pre (g0 a) 0 (fun b hb => by rw [hps]; exact List.mem_append_left _ hb) (h0 a)
  · rw [hps]; simp
theorem pb_size_lt_pow {v k : ℕ} (h : v < 2 ^ k) : v.size ≤ k := Nat.size_le.mpr h
theorem pb_size_le_pow {v k : ℕ} (h : v ≤ 2 ^ k) : v.size ≤ k + 1 :=
  Nat.size_le.mpr (by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega)
theorem pb_decStep_poly : Poly (fun x : (Bool × ℕ × ℕ × List ℕ) × Bool => decStep x.1 x.2) := by
  unfold decStep; fun_prop
def pb_decInv (k : ℕ) (st : Bool × ℕ × ℕ × List ℕ) : Prop :=
  st.2.1 < 2 ^ k ∧ st.2.2.1 ≤ 2 ^ k ∧ (∀ v ∈ st.2.2.2, v < 2 ^ k) ∧ st.2.2.2.length ≤ k
theorem pb_decInv_step (k : ℕ) (st : Bool × ℕ × ℕ × List ℕ) (b : Bool) (h : pb_decInv k st) :
    pb_decInv (k + 1) (decStep st b) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hk1 := Nat.one_le_two_pow (n := k)
  unfold decStep
  rcases st with ⟨f, c, w, l⟩
  dsimp only at h1 h2 h3 h4 ⊢
  cases f
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, pb_decInv, List.mem_cons, List.length_cons]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rintro v (rfl | hv)
      · omega
      · have := h3 v hv; omega
    · simp only [Bool.false_eq_true, ↓reduceIte, pb_decInv]
      refine ⟨by omega, by omega, fun v hv => by have := h3 v hv; omega, by omega⟩
  · simp only [↓reduceIte, pb_decInv]
    refine ⟨by split_ifs <;> omega, by omega, fun v hv => by have := h3 v hv; omega, by omega⟩
theorem pb_decodeNats : Poly decodeNats := by
  unfold decodeNats
  have hb : (Polynomial.X * Polynomial.X * 4 + Polynomial.X * 8 + 8 : Polynomial ℕ) =
      (Polynomial.X * Polynomial.X * 4 + Polynomial.X * 8 + 8 : Polynomial ℕ) := rfl
  have hf : Poly (fun w : List Bool => w.foldl decStep (false, 0, 1, [])) := by
    refine pb_foldl_inv (op := fun (_ : List Bool) st b => decStep st b) (xs := fun w => w)
      (g0 := fun _ => (false, 0, 1, [])) ?_ (by fun_prop) (by fun_prop)
      (fun _ k st => pb_decInv k st) ?_ ?_ (Polynomial.X * Polynomial.X * 4 + Polynomial.X * 8 + 8) ?_
    · exact Poly.comp pb_decStep_poly (Poly.pair (Poly.comp Poly.fst Poly.snd) (Poly.comp Poly.snd Poly.snd))
    · intro _; simp [pb_decInv]
    · intro a k g b h _; exact pb_decInv_step k g b h
    · intro a k g h hk
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hka : k ≤ (enc a).length := hk.trans (pb_enc_list_length a)
      have e1 := pb_size_lt_pow h1
      have e2 := pb_size_le_pow h2
      have e3 : (enc g.2.2.2).length ≤ g.2.2.2.length * (2 * k + 1) :=
        pb_enc_list_le _ k (fun v hv => by rw [pb_enc_nat]; exact pb_size_lt_pow (h3 v hv))
      have e4 : g.2.2.2.length * (2 * k + 1) ≤ k * (2 * k + 1) := Nat.mul_le_mul_right _ h4
      have e5 : k * (2 * k + 1) ≤ (enc a).length * (2 * (enc a).length + 1) :=
        Nat.mul_le_mul hka (by omega)
      have eb : (enc g.1).length = 1 := rfl
      rw [pb_enc_pair, pb_enc_pair, pb_enc_pair, eb, pb_enc_nat, pb_enc_nat]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      nlinarith
  have : Poly (fun w : List Bool => (w.foldl decStep (false, 0, 1, [])).2.2.2) :=
    Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd hf))
  exact Poly.comp (Poly.of_program (PolyProgram.listReverse enc 0)) this
open PolyEvalDS.LargeChar in
def pb_blk (j c : ℕ) : List Bool :=
  [true, false, true, true, false, true] ++ encNat c ++ [false, false] ++ encNat j
open PolyEvalDS.LargeChar in
theorem pb_encAF_linForm (cs : List ℕ) : ∀ i, encAF (linForm i cs) =
    ((List.range cs.length).zip cs).flatMap (fun jc => pb_blk (i + jc.1) jc.2) ++ ([false, true] ++ encNat 0) := by
  induction cs with
  | nil => intro i; simp [linForm, encAF]
  | cons c cs ih =>
    intro i
    rw [List.length_cons, List.range_succ_eq_map, List.zip_cons_cons, List.zip_map_left,
      List.flatMap_cons, List.flatMap_map]
    simp only [linForm, encAF, ih (i + 1), pb_blk, Prod.map_fst, Prod.map_snd, id_eq, Nat.add_zero,
      List.append_assoc, List.cons_append, List.nil_append, Nat.succ_eq_add_one]
    have : ∀ x : ℕ × ℕ, i + (x.1 + 1) = i + 1 + x.1 := fun x => by omega
    simp only [this]
open PolyEvalDS.LargeChar in
theorem pb_outW_eq (pts : List (List ℕ × ℕ)) : outW pts =
    (encNat pts.length ++ pts.flatMap (fun x => encNat x.1.length ++ x.1.flatMap encNat)) ++
    ((((List.range pts.length).zip (pts.map Prod.snd)).flatMap (fun jc => pb_blk jc.1 jc.2)) ++
      ([false, true] ++ encNat 0)) := by
  unfold outW
  rw [pb_encAF_linForm]
  simp only [encList, encPtL, List.length_map, List.flatMap_map, Nat.zero_add]
theorem pb_outW : Poly outW := by
  have : outW = fun pts => _ := funext pb_outW_eq
  rw [this]
  unfold pb_blk
  fun_prop
section comp
variable {α : Type} [Coding α]
attribute [local irreducible] planW in
@[fun_prop] theorem pb_planW_c {w : α → List Bool} {d B : α → ℕ} (h1 : Poly w) (h2 : Poly d) (h3 : Poly B) :
    Poly (fun x => planW (w x) (d x) (B x)) := Poly.comp (f := fun x : List Bool × ℕ × ℕ => planW x.1 x.2.1 x.2.2) poly_planW (Poly.pair h1 (Poly.pair h2 h3))
attribute [local irreducible] DgW in
@[fun_prop] theorem pb_DgW_c {w : α → List Bool} {d B : α → ℕ} (h1 : Poly w) (h2 : Poly d) (h3 : Poly B) :
    Poly (fun x => DgW (w x) (d x) (B x)) := Poly.comp (f := fun x : List Bool × ℕ × ℕ => DgW x.1 x.2.1 x.2.2) poly_DgW (Poly.pair h1 (Poly.pair h2 h3))
attribute [local irreducible] nextBW in
@[fun_prop] theorem pb_nextBW_c {w : α → List Bool} {d B : α → ℕ} (h1 : Poly w) (h2 : Poly d) (h3 : Poly B) :
    Poly (fun x => nextBW (w x) (d x) (B x)) := Poly.comp (f := fun x : List Bool × ℕ × ℕ => nextBW x.1 x.2.1 x.2.2) poly_nextBW (Poly.pair h1 (Poly.pair h2 h3))
attribute [local irreducible] activeW in
@[fun_prop] theorem pb_activeW_c {w : α → List Bool} {d t B : α → ℕ} (h1 : Poly w) (h2 : Poly d)
    (h3 : Poly t) (h4 : Poly B) : Poly (fun x => activeW (w x) (d x) (t x) (B x)) :=
  Poly.comp (f := fun x : List Bool × ℕ × ℕ × ℕ => activeW x.1 x.2.1 x.2.2.1 x.2.2.2) poly_activeW (Poly.pair h1 (Poly.pair h2 (Poly.pair h3 h4)))
attribute [local irreducible] nchildW in
@[fun_prop] theorem pb_nchildW_c {w : α → List Bool} {d t B : α → ℕ} (h1 : Poly w) (h2 : Poly d)
    (h3 : Poly t) (h4 : Poly B) : Poly (fun x => nchildW (w x) (d x) (t x) (B x)) :=
  Poly.comp (f := fun x : List Bool × ℕ × ℕ × ℕ => nchildW x.1 x.2.1 x.2.2.1 x.2.2.2) poly_nchildW (Poly.pair h1 (Poly.pair h2 (Poly.pair h3 h4)))
attribute [local irreducible] bstepW in
@[fun_prop] theorem pb_bstepW_c {w : α → List Bool} {d t B : α → ℕ} (h1 : Poly w) (h2 : Poly d)
    (h3 : Poly t) (h4 : Poly B) : Poly (fun x => bstepW (w x) (d x) (t x) (B x)) :=
  Poly.comp (f := fun x : List Bool × ℕ × ℕ × ℕ => bstepW x.1 x.2.1 x.2.2.1 x.2.2.2) poly_bstepW (Poly.pair h1 (Poly.pair h2 (Poly.pair h3 h4)))
attribute [local irreducible] digitsW in
@[fun_prop] theorem pb_digitsW_c {w : α → List Bool} {β r a : α → ℕ} (h1 : Poly w) (h2 : Poly β)
    (h3 : Poly r) (h4 : Poly a) : Poly (fun x => digitsW (w x) (β x) (r x) (a x)) :=
  Poly.comp (f := fun x : List Bool × ℕ × ℕ × ℕ => digitsW x.1 x.2.1 x.2.2.1 x.2.2.2) poly_digitsW (Poly.pair h1 (Poly.pair h2 (Poly.pair h3 h4)))
attribute [local irreducible] horner in
@[fun_prop] theorem pb_horner_c {k : α → ℕ} {ds : α → List ℕ} (h1 : Poly k) (h2 : Poly ds) :
    Poly (fun x => horner (k x) (ds x)) := Poly.comp (f := fun x : ℕ × List ℕ => horner x.1 x.2) poly_horner (Poly.pair h1 h2)
attribute [local irreducible] coefW in
@[fun_prop] theorem pb_coefW_c {pad : α → List Unit} {p β D k : α → ℕ} (h1 : Poly pad) (h2 : Poly p)
    (h3 : Poly β) (h4 : Poly D) (h5 : Poly k) :
    Poly (fun x => coefW (pad x) (md (p x)) (β x) (D x) (k x)) :=
  Poly.comp (f := fun x : List Unit × ℕ × ℕ × ℕ × ℕ => coefW x.1 (md x.2.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2) poly_coefW (Poly.pair h1 (Poly.pair h2 (Poly.pair h3 (Poly.pair h4 h5))))
@[fun_prop] theorem pb_md_c {p : α → ℕ} (h : Poly p) : Poly (fun x => md (p x)) := by
  unfold md; fun_prop
theorem pb_min_base : Poly (fun x : ℕ × ℕ => min x.1 x.2) := by
  have : (fun x : ℕ × ℕ => min x.1 x.2) = fun x => if x.1 ≤ x.2 then x.1 else x.2 := by
    funext x; exact Nat.min_def
  rw [this]; fun_prop
@[fun_prop] theorem pb_min_c {a b : α → ℕ} (h1 : Poly a) (h2 : Poly b) : Poly (fun x => min (a x) (b x)) :=
  Poly.comp pb_min_base (Poly.pair h1 h2)
attribute [local irreducible] rng in
@[fun_prop] theorem pb_rngU_c {pad : α → List Unit} {s : α → ℕ} (h1 : Poly pad) (h2 : Poly s) :
    Poly (fun x => rng (pad x) (s x)) :=
  Poly.comp (f := fun x : List Unit × ℕ => rng x.1 x.2) poly_rngU (Poly.pair h1 h2)
attribute [local irreducible] rng in
@[fun_prop] theorem pb_rngB_c {pad : α → List Bool} {s : α → ℕ} (h1 : Poly pad) (h2 : Poly s) :
    Poly (fun x => rng (pad x) (s x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => rng x.1 x.2) poly_rngB (Poly.pair h1 h2)
end comp
theorem pb_stepPts : Poly (fun x : List Bool × List Unit × ℕ × ℕ × ℕ × List (List ℕ × ℕ) =>
    stepPts x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  unfold stepPts; fun_prop
theorem pb_lstep : Poly (fun x : List Bool × List Unit × ℕ × ℕ × ℕ × (ℕ × List (List ℕ × ℕ)) =>
    lstep x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  have h := pb_stepPts
  unfold lstep; fun_prop
theorem pb_range_filter (k n : ℕ) :
    (List.range n).filter (fun i => decide (i < k)) = List.range (min k n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n < k
    · simp [h, Nat.min_def]
      split_ifs <;> first | omega | simp [List.range_succ]
    · simp [h]
      congr 1; omega
theorem pb_rng_length_le {β : Type} (bud : List β) (s : ℕ) : (rng bud s).length ≤ s := by
  unfold rng; rw [pb_range_filter]; simp
theorem pb_rng_length_le' {β : Type} (bud : List β) (s : ℕ) : (rng bud s).length ≤ bud.length := by
  unfold rng; rw [pb_range_filter]; simp
theorem pb_getD_size (l : List ℕ) (i : ℕ) : (l[i]?.getD 0).size ≤ (enc l).length := by
  cases h : l[i]? with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    rw [← pb_enc_nat]
    exact pb_enc_list_mem l v (List.mem_of_getElem? h)
theorem pb_size_md (q : ℕ) : (md q).size ≤ q.size + 1 := by
  unfold md; split_ifs
  · simp [Nat.size_one]
  · omega
theorem pb_size_lt_md {q v : ℕ} (h : v < md q) : v.size ≤ q.size + 1 :=
  (Nat.size_le_size h.le).trans (pb_size_md q)
theorem pb_stepPts_length (w : List Bool) (pad : List Unit) (p d B : ℕ) (pts : List (List ℕ × ℕ)) :
    (stepPts w pad p d B pts).length = pts.length * (rng pad (DgW w d B + 1)).length := by
  unfold stepPts
  induction pts with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]; ring
theorem pb_stepPts_mem (w : List Bool) (pad : List Unit) (p d B : ℕ) (pts : List (List ℕ × ℕ))
    (y : List ℕ × ℕ) (hy : y ∈ stepPts w pad p d B pts) :
    ∃ xc ∈ pts, y.1.length = xc.1.length ∧ (∀ v ∈ y.1, v ≤ nextBW w d B) ∧ y.2 < md p := by
  unfold stepPts at hy
  simp only [List.mem_flatMap, List.mem_map] at hy
  obtain ⟨xc, hxc, kc, ⟨k, _, rfl⟩, rfl⟩ := hy
  refine ⟨xc, hxc, by simp, ?_, Nat.mod_lt _ (by unfold md; split_ifs <;> omega)⟩
  intro v hv
  simp only [List.mem_map] at hv
  obtain ⟨a, _, rfl⟩ := hv
  exact min_le_right _ _
attribute [local irreducible] decodeNats in
@[fun_prop] theorem pb_decodeNats_c {α : Type} [Coding α] {w : α → List Bool} (h : Poly w) :
    Poly (fun x => decodeNats (w x)) := Poly.comp (f := decodeNats) pb_decodeNats h
theorem pb_drop_closed (k : ℕ) : Poly (fun l : List ℕ => l.drop k) := by
  induction k with
  | zero => exact (Poly.identity : Poly (id : List ℕ → List ℕ))
  | succ k ih =>
    have : (fun l : List ℕ => l.drop (k + 1)) = fun l => (l.drop k).tail := by
      funext l; rw [List.tail_drop]
    rw [this]; exact Poly.comp Poly.list_tail ih
@[fun_prop] theorem pb_drop {α : Type} [Coding α] (k : ℕ) {l : α → List ℕ} (h : Poly l) :
    Poly (fun x => (l x).drop k) := Poly.comp (pb_drop_closed k) h
attribute [local irreducible] lstep in
@[fun_prop] theorem pb_lstep_c {α : Type} [Coding α] {w : α → List Bool} {pad : α → List Unit}
    {p d t : α → ℕ} {st : α → ℕ × List (List ℕ × ℕ)} (h1 : Poly w) (h2 : Poly pad) (h3 : Poly p)
    (h4 : Poly d) (h5 : Poly t) (h6 : Poly st) :
    Poly (fun x => lstep (w x) (pad x) (p x) (d x) (t x) (st x)) :=
  Poly.comp (f := fun x : List Bool × List Unit × ℕ × ℕ × ℕ × (ℕ × List (List ℕ × ℕ)) =>
    lstep x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) pb_lstep
    (Poly.pair h1 (Poly.pair h2 (Poly.pair h3 (Poly.pair h4 (Poly.pair h5 h6)))))
def pb_runInv (B0 : ℕ) (S : ℕ) (alen : ℕ) (padlen : ℕ) (p : ℕ) (st : ℕ × List (List ℕ × ℕ)) : Prop :=
  st.1 ≤ B0 ∧ st.2.length ≤ padlen + 1 ∧
    ∀ y ∈ st.2, y.1.length = alen ∧ (∀ v ∈ y.1, v.size ≤ S) ∧ y.2 < md p
theorem pb_runInv_step (w : List Bool) (pad : List Unit) (p d t B0 S alen : ℕ)
    (hB0 : B0.size ≤ S) (st : ℕ × List (List ℕ × ℕ))
    (h : pb_runInv B0 S alen pad.length p st) : pb_runInv B0 S alen pad.length p (lstep w pad p d t st) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold lstep
  split_ifs with hg
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨hact, hcap⟩ := hg
    have hlt : nextBW w d st.1 < st.1 := by
      unfold activeW at hact; simp only [Bool.and_eq_true, decide_eq_true_eq] at hact; exact hact.2
    have hnc : nchildW w d t st.1 = DgW w d st.1 + 1 := by unfold nchildW; simp [hact]
    refine ⟨by omega, ?_, ?_⟩
    · show (stepPts w pad p d st.1 st.2).length ≤ pad.length + 1
      rw [pb_stepPts_length]
      have := pb_rng_length_le pad (DgW w d st.1 + 1)
      have : st.2.length * (rng pad (DgW w d st.1 + 1)).length ≤ st.2.length * (DgW w d st.1 + 1) :=
        Nat.mul_le_mul_left _ this
      rw [hnc] at hcap
      nlinarith
    · intro y hy
      obtain ⟨xc, hxc, hl, hv, hc⟩ := pb_stepPts_mem w pad p d st.1 st.2 y hy
      refine ⟨by rw [hl]; exact (h3 xc hxc).1, fun v hvv => ?_, hc⟩
      have := hv v hvv
      exact (Nat.size_le_size (by omega : v ≤ B0)).trans hB0
  · exact ⟨h1, h2, h3⟩
theorem pb_range_two : Poly (fun x : List Bool × List Unit => List.range (x.2.length + x.1.length)) := by
  have : (fun x : List Bool × List Unit => List.range (x.2.length + x.1.length)) =
      fun x => List.range (x.2 ++ x.1.map (fun _ => ())).length := by
    funext x; simp
  rw [this]
  have h : Poly (fun x : List Bool × List Unit => x.2 ++ x.1.map (fun _ => ())) := by fun_prop
  exact Poly.comp (f := fun xs : List Unit => List.range xs.length) Poly.list_indices h
theorem pb_runA : Poly (fun x : List Bool × List Unit =>
    runA x.1 x.2 ((decodeNats x.1)[0]?.getD 0) ((decodeNats x.1)[2]?.getD 0)
      ((decodeNats x.1)[4]?.getD 0) ((decodeNats x.1)[3]?.getD 0) ((decodeNats x.1).drop 6)) := by
  obtain ⟨Pd, hPd⟩ := pb_bound pb_decodeNats
  unfold runA
  refine pb_foldl_inv (op := fun (x : List Bool × List Unit) st (_ : ℕ) => lstep x.1 x.2
      ((decodeNats x.1)[0]?.getD 0) ((decodeNats x.1)[2]?.getD 0) ((decodeNats x.1)[4]?.getD 0) st)
    (xs := fun x => List.range (x.2.length + x.1.length))
    (g0 := fun x => ((decodeNats x.1)[3]?.getD 0,
      [((decodeNats x.1).drop 6, 1 % md ((decodeNats x.1)[0]?.getD 0))]))
    (by fun_prop) pb_range_two (by fun_prop)
    (fun x _ st => pb_runInv ((decodeNats x.1)[3]?.getD 0) (enc (decodeNats x.1)).length
      ((decodeNats x.1).drop 6).length x.2.length ((decodeNats x.1)[0]?.getD 0) st)
    ?_ ?_ (2 * Pd + 1 + (Polynomial.X + 1) * (2 * (2 * (Pd * (2 * Pd + 1)) + 1 + (Pd + 1)) + 1)) ?_
  · intro x
    refine ⟨le_rfl, by simp, ?_⟩
    intro y hy
    simp only [List.mem_singleton] at hy
    subst hy
    refine ⟨rfl, fun v hv => ?_, Nat.mod_lt _ (by unfold md; split_ifs <;> omega)⟩
    rw [← pb_enc_nat]
    exact pb_enc_list_mem _ v (List.mem_of_mem_drop hv)
  · intro x k st b h _
    exact pb_runInv_step _ _ _ _ _ _ _ _ (pb_getD_size _ _) st h
  · intro x k st h _
    obtain ⟨h1, h2, h3⟩ := h
    set S := (enc (decodeNats x.1)).length with hSdef
    set N := (enc x).length with hN
    have hx1 : (enc x.1).length ≤ N := by rw [hN, pb_enc_pair]; omega
    have hx2 : (enc x.2).length ≤ N := by rw [hN, pb_enc_pair]; omega
    have hpad : x.2.length ≤ N := (pb_enc_list_length x.2).trans hx2
    have hS : S ≤ Pd.eval N := (hPd x.1).trans (polynomial_eval_mono Pd hx1)
    set Q := Pd.eval N with hQ
    have hB0 := pb_getD_size (decodeNats x.1) 3
    have hp := pb_getD_size (decodeNats x.1) 0
    have halen : ((decodeNats x.1).drop 6).length ≤ S :=
      (by simp only [List.length_drop]; omega : _ ≤ (decodeNats x.1).length).trans (pb_enc_list_length _)
    have hst1 : st.1.size ≤ S := (Nat.size_le_size h1).trans hB0
    have hE : ∀ y ∈ st.2, (enc y).length ≤ 2 * (Q * (2 * Q + 1)) + 1 + (Q + 1) := by
      intro y hy
      obtain ⟨hy1, hy2, hy3⟩ := h3 y hy
      have e1 : (enc y.1).length ≤ y.1.length * (2 * S + 1) :=
        pb_enc_list_le _ S (fun v hv => by rw [pb_enc_nat]; exact hy2 v hv)
      have e2 : y.1.length * (2 * S + 1) ≤ Q * (2 * Q + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have e3 := pb_size_lt_md hy3
      rw [pb_enc_pair, pb_enc_nat]
      omega
    have hL := pb_enc_list_le st.2 _ hE
    have hL2 : st.2.length * (2 * (2 * (Q * (2 * Q + 1)) + 1 + (Q + 1)) + 1) ≤
        (N + 1) * (2 * (2 * (Q * (2 * Q + 1)) + 1 + (Q + 1)) + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [pb_enc_pair, pb_enc_nat]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
      Polynomial.eval_one, ← hQ]
    omega
theorem poly_fW : Automatic.Poly fW := by
  unfold fW
  exact Poly.comp (f := outW) pb_outW (Poly.comp Poly.snd pb_runA)
theorem pb_foldl_mul_const {β : Type} (l : List β) (x c : ℕ) :
    l.foldl (fun acc _ => acc * x) c = c * x ^ l.length := by
  induction l generalizing c with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, List.length_cons, pow_succ]; ring
theorem pb_planW_snd_le (w : List Bool) (d B : ℕ) : (planW w d B).2 ≤ 2 ^ (w.length + 1) := by
  unfold planW
  have h1 : 2 ≤ 2 ^ (w.length + 1) := by
    have := Nat.one_le_two_pow (n := w.length); rw [pow_succ]; omega
  split_ifs
  · show powW w 2 (jOf d B) ≤ _
    unfold powW
    rw [pb_foldl_mul_const, one_mul]
    exact (Nat.pow_le_pow_right (by norm_num) (pb_rng_length_le' w _)).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact h1
theorem pb_size_mul (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
theorem pb_nchildW_size (w : List Bool) (d t B : ℕ) :
    (nchildW w d t B).size ≤ w.length + d.size + 3 := by
  have hp := pb_planW_snd_le w d B
  have hle : nchildW w d t B ≤ 2 ^ (w.length + 1) * (d + 1) := by
    unfold nchildW DgW
    have : 1 ≤ 2 ^ (w.length + 1) := Nat.one_le_two_pow
    split_ifs
    · have : ((planW w d B).2 - 1) * d ≤ 2 ^ (w.length + 1) * d :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · nlinarith
  have h1 := Nat.size_le_size hle
  have h2 := pb_size_mul (2 ^ (w.length + 1)) (d + 1)
  have h3 : (2 ^ (w.length + 1)).size = w.length + 2 := by rw [Nat.size_pow]
  have h4 : (d + 1).size ≤ d.size + 1 := by
    rw [Nat.size_le]; have := Nat.lt_size_self d; rw [pow_succ]; omega
  omega
theorem pb_bstepW_le (w : List Bool) (d t B : ℕ) : bstepW w d t B ≤ B := by
  unfold bstepW
  split_ifs with h
  · unfold activeW at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
  · exact le_rfl
theorem pb_cnt : Poly (fun x : List Bool × ℕ × ℕ × ℕ => cnt x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold cnt
  refine FptBridge.poly_foldl_grow
    (op := fun (x : List Bool × ℕ × ℕ × ℕ) (st : ℕ × ℕ) (_ : ℕ) =>
      (bstepW x.1 x.2.1 x.2.2.1 st.1, st.2 * nchildW x.1 x.2.1 x.2.2.1 st.1))
    (xs := fun x => List.range x.1.length) (g0 := fun x => (x.2.2.2, 1))
    (by fun_prop)
    (Poly.comp (f := fun xs : List Bool => List.range xs.length) Poly.list_indices Poly.fst)
    (by fun_prop) 0 (2 * Polynomial.X + 3) ?_
  intro a g b
  have e1 := Nat.size_le_size (pb_bstepW_le a.1 a.2.1 a.2.2.1 g.1)
  have e2 := pb_size_mul g.2 (nchildW a.1 a.2.1 a.2.2.1 g.1)
  have e3 := pb_nchildW_size a.1 a.2.1 a.2.2.1 g.1
  have hw : a.1.length ≤ (enc a).length :=
    (pb_enc_list_length a.1).trans (by rw [pb_enc_pair a]; omega)
  have hd : a.2.1.size ≤ (enc a).length := by
    rw [← pb_enc_nat]
    have := pb_enc_pair a; have := pb_enc_pair a.2; omega
  simp only [pb_enc_pair, pb_enc_nat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  simp only [pb_enc_pair, pb_enc_nat] at hw hd
  omega
theorem poly_kfW : Automatic.Poly kfW := by
  unfold kfW
  have hs : Poly (fun x : ℕ => Nat.size x) := Poly.of_program PolyProgram.natSize
  have hc : Poly (fun w : List Bool => cnt w ((decodeNats w)[2]?.getD 0) ((decodeNats w)[4]?.getD 0)
      ((decodeNats w)[3]?.getD 0)) :=
    Poly.comp (f := fun x : List Bool × ℕ × ℕ × ℕ => cnt x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun w : List Bool => (w, (decodeNats w)[2]?.getD 0, (decodeNats w)[4]?.getD 0,
        (decodeNats w)[3]?.getD 0)) pb_cnt (by fun_prop)
  exact Poly.comp hs (Poly.comp Poly.snd hc)
end PEDS
namespace PEDS
open PolyEvalDS.LargeChar
universe u
theorem mn_stab (d t B0 j : ℕ) (hj : bseq d t B0 j ≤ t) :
    ∀ i, j ≤ i → bseq d t B0 i = bseq d t B0 j ∧ nprod d t B0 i = nprod d t B0 j := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ i hi ih =>
    have hna : ¬ active0 d t (bseq d t B0 i) := by
      rw [ih.1]; unfold active0; omega
    refine ⟨?_, ?_⟩
    · simp only [bseq, hna, if_false]; exact ih.1
    · simp only [nprod, hna, if_false, mul_one]; exact ih.2
theorem mn_bseq_le (d t B0 : ℕ) : ∀ i, bseq d t B0 i ≤ B0 := by
  intro i
  induction i with
  | zero => simp [bseq]
  | succ i ih =>
    simp only [bseq]
    split_ifs with h
    · exact le_trans (le_of_lt h.2) ih
    · exact ih
theorem mn_inputWord_length (I : DSInstance) (a : Fin I.n → ℕ) :
    (inputWord I a).length = 2 * (Nat.size I.p + Nat.size I.n + Nat.size I.d + Nat.size I.B +
      Nat.size I.t + Nat.size I.aux) + 6 + ((List.ofFn a).map (fun x => 2 * Nat.size x + 1)).sum := by
  simp only [inputWord, List.length_append, encNat_length, List.length_flatMap]
  ring
theorem mn_sum_le {n : ℕ} (a : Fin n → ℕ) (K : ℕ) (h : ∀ j, 2 * Nat.size (a j) + 1 ≤ K) :
    ((List.ofFn a).map (fun x => 2 * Nat.size x + 1)).sum ≤ n * K := by
  have : ∀ x ∈ (List.ofFn a).map (fun x => 2 * Nat.size x + 1), x ≤ K := by
    intro x hx
    simp only [List.mem_map, List.mem_ofFn] at hx
    obtain ⟨y, ⟨j, rfl⟩, rfl⟩ := hx
    exact h j
  have h2 := List.sum_le_card_nsmul _ K this
  simpa [List.length_map, List.length_ofFn, smul_eq_mul] using h2
theorem mn_size_le_self (m : ℕ) : Nat.size m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have := Nat.size_le.2 (show m < 2 ^ m from Nat.lt_two_pow_self)
    exact this
theorem mn_nprod_pos (d t B0 : ℕ) : ∀ i, 1 ≤ nprod d t B0 i := by
  intro i
  induction i with
  | zero => simp [nprod]
  | succ i ih =>
    simp only [nprod]
    split_ifs <;> nlinarith
theorem mn_point (I : DSInstance) (hp : I.p.Prime) (hd1 : 1 ≤ I.d) (hB : I.B = I.p - 1)
    (haux : I.aux = 0) (Q : ℝ) (a : Fin I.n → ℕ) (ha : ∀ j, a j ≤ I.B)
    (hterm : bseq I.d I.t I.B (Nat.size I.B + 2 * Nat.size I.d) ≤ I.t)
    (hDp : ∀ B, active0 I.d I.t B → B ≤ I.B → Dg0 I.d B < I.p)
    (hQ : (nprod I.d I.t I.B (Nat.size I.B + 2 * Nat.size I.d) : ℝ) ≤ Q) :
    kfW (inputWord I a) = Nat.size (nprod I.d I.t I.B (Nat.size I.B + 2 * Nat.size I.d)) ∧
    ∃ (idx : List (Fin I.n → ℕ)) (e : AF ℕ), DecodesAt.{u} I a idx e ∧ (idx.length : ℝ) ≤ Q ∧
      fW (inputWord I a, List.replicate (2 ^ kfW (inputWord I a)) ()) = outputWord I idx e := by
  haveI : Fact I.p.Prime := ⟨hp⟩
  have hdec : decodeNats (inputWord I a) = [I.p, I.n, I.d, I.B, I.t, I.aux] ++ List.ofFn a :=
    decode_inputWord I a
  have hwlen := mn_inputWord_length I a
  generalize hw : inputWord I a = w at hdec hwlen ⊢
  have hbud : Nat.size I.d + Nat.size I.B + 2 ≤ w.length := by rw [hwlen]; omega
  have hF0 : Nat.size I.B + 2 * Nat.size I.d ≤ w.length := by rw [hwlen]; omega
  have hseq := bridge_seq w I.d I.t I.B hd1 hbud
  generalize hN : nprod I.d I.t I.B (Nat.size I.B + 2 * Nat.size I.d) = N at hQ ⊢
  have hstab := mn_stab I.d I.t I.B _ hterm
  have hκ : kfW w = Nat.size N := by
    unfold kfW
    rw [hdec]
    simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some]
    rw [cnt_eq, (hseq _).2, (hstab _ hF0).2, hN]
  refine ⟨hκ, ?_⟩
  rw [hκ]
  generalize hpad : List.replicate (2 ^ Nat.size N) () = pad
  have hpadlen : pad.length = 2 ^ Nat.size N := by rw [← hpad, List.length_replicate]
  have hFF : Nat.size I.B + 2 * Nat.size I.d ≤ pad.length + w.length := by omega
  have hterm' : bseqW w I.d I.t I.B (pad.length + w.length) ≤ I.t := by
    rw [(hseq _).1, (hstab _ hFF).1]; exact hterm
  have hcap : nprodW w I.d I.t I.B (pad.length + w.length) ≤ pad.length := by
    rw [(hseq _).2, (hstab _ hFF).2, hpadlen, hN]
    exact le_of_lt (Nat.lt_size_self N)
  have hvalid : ∀ i, activeW w I.d I.t (bseqW w I.d I.t I.B i) = true →
      DgW w I.d (bseqW w I.d I.t I.B i) < I.p ∧
      (planW w I.d (bseqW w I.d I.t I.B i)).2 - 1 ≤ w.length ∧
      1 ≤ (planW w I.d (bseqW w I.d I.t I.B i)).1 ∧
      1 ≤ (planW w I.d (bseqW w I.d I.t I.B i)).2 := by
    intro i hi
    rw [(hseq i).1] at hi ⊢
    have hle := mn_bseq_le I.d I.t I.B i
    obtain ⟨h1, h2, _, h4, h5, h6, h7⟩ := bridge w I.d I.t I.B hd1 hbud _ hle
    have hact : active0 I.d I.t (bseq I.d I.t I.B i) := h4.1 hi
    rw [h1, h2]
    exact ⟨hDp _ hact hle, h5, h6, h7⟩
  obtain ⟨hlen, hpts, hsum⟩ := runA_spec (p := I.p) I.d I.t I.B w pad a ha hterm' hvalid hcap
  generalize hres : (runA w pad I.p I.d I.t I.B (List.ofFn a)).2 = res at hlen hpts hsum
  have hlenN : res.length = N := by
    rw [hlen, (hseq _).2, (hstab _ hFF).2, hN]
  have hout : fW (w, pad) = outW res := by
    unfold fW
    rw [hdec, ← hres, haux]
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, List.drop_succ_cons, List.drop_zero]
  have hres_len : ∀ y ∈ res, y.1.length = I.n := fun y hy => (hpts y hy).1
  refine ⟨res.map (fun y => fun j : Fin I.n => y.1.getD j 0), linForm 0 (res.map Prod.snd),
    ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro z hz j
      simp only [List.mem_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hj : (j : ℕ) < y.1.length := by rw [hres_len y hy]; exact j.2
      show y.1.getD j 0 ≤ I.t
      rw [List.getD_eq_getElem _ _ hj]
      exact (hpts y hy).2 _ (List.getElem_mem hj)
    · rw [List.length_map]
      have := linForm_varsBelow (res.map Prod.snd)
      rwa [List.length_map] at this
    · intro F _ _ f hf
      have hg := linForm_eval (R := F) res (fun l => cellValue I.p f (fun j => l.getD j 0))
      have heq : (fun j => cellValue I.p f
          ((res.map (fun y => fun j : Fin I.n => y.1.getD j 0)).getD j (fun _ => 0))) =
          (fun j => cellValue I.p f (fun i => ((res.map Prod.fst).getD j []).getD i 0)) := by
        funext j
        congr 1
        funext i
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases res[j]? <;> simp
      rw [heq, hg]
      exact hsum F f hf
  · rw [List.length_map, hlenN]; exact hQ
  · rw [hout, outW_eq I res hres_len]
theorem mn_time (I : DSInstance) (a : Fin I.n → ℕ) (ha : ∀ j, a j ≤ I.B) (hBp : I.B < I.p)
    (N : ℕ) (hN1 : 1 ≤ N) (Q : ℝ) (hNQ : (N : ℝ) ≤ Q) (C : ℕ) :
    C * 2 ^ (C * Nat.size N) * ((inputWord I a).length + 1) ^ C ≤
      (Polynomial.C (C * 40 ^ C) * Polynomial.X ^ (3 * C)).eval (timeParam I Q) := by
  have hwlen := mn_inputWord_length I a
  set τ := timeParam I Q with hτ
  have hτdef : τ = I.n + Nat.size I.p + I.d + Nat.size I.B + Nat.size I.t + Nat.size I.aux +
      ⌈Q⌉₊ := rfl
  have hNτ : N ≤ τ := by
    have : N ≤ ⌈Q⌉₊ := by exact_mod_cast le_trans hNQ (Nat.le_ceil Q)
    omega
  have hτ1 : 1 ≤ τ := le_trans hN1 hNτ
  have h2N : 2 ^ Nat.size N ≤ 2 * τ := by
    have h1 : 2 ^ (Nat.size N - 1) ≤ N := by
      apply Nat.lt_size.1
      have := Nat.size_pos.2 hN1
      omega
    have h2 : 2 ^ Nat.size N = 2 * 2 ^ (Nat.size N - 1) := by
      rw [← pow_succ']
      congr 1
      have := Nat.size_pos.2 hN1
      omega
    omega
  have hsa : ∀ j, 2 * Nat.size (a j) + 1 ≤ 2 * Nat.size I.p + 1 := by
    intro j
    have := Nat.size_le_size (le_of_lt (lt_of_le_of_lt (ha j) hBp))
    omega
  have hsum := mn_sum_le a _ hsa
  have hn := mn_size_le_self I.n
  have hd := mn_size_le_self I.d
  have hw : (inputWord I a).length + 1 ≤ 14 * τ ^ 2 := by
    rw [hwlen]
    have h3 : I.n * (2 * Nat.size I.p + 1) ≤ τ * (2 * τ + 1) := by
      apply Nat.mul_le_mul <;> omega
    nlinarith
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  calc C * 2 ^ (C * Nat.size N) * ((inputWord I a).length + 1) ^ C
      ≤ C * (2 * τ) ^ C * (14 * τ ^ 2) ^ C := by
        have hp2 : 2 ^ (C * Nat.size N) = (2 ^ Nat.size N) ^ C := by
          rw [← pow_mul, mul_comm]
        rw [hp2]
        apply Nat.mul_le_mul
        · apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left h2N C
        · exact Nat.pow_le_pow_left hw C
    _ = C * 28 ^ C * τ ^ (3 * C) := by
        have h28 : (28 : ℕ) ^ C = 2 ^ C * 14 ^ C := by rw [← mul_pow]; norm_num
        rw [h28]; ring
    _ ≤ C * 40 ^ C * τ ^ (3 * C) := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left (by norm_num) C
theorem main_thm :
    ∃ (c₁ c₂ : ℝ) (d₀ : ℕ), 0 < c₁ ∧
      IsDatastructureFamily.{u} (ι := Thm12Params d₀)
        (fun P => ⟨P.p, P.n, P.d, P.p - 1, ⌊(4 + 4 * P.ε) * (P.d : ℝ)⌋₊, 0⟩)
        (fun P => (c₁ * (P.d : ℝ)) ^
            (Real.logb 2 (Real.log (Real.log P.p)) + Real.logb 2 (Real.log P.d) -
              Real.logb 2 P.ε + c₂) *
          Real.log P.p) ∧
      ∀ δ : ℝ, 0 < δ → ∃ d₁ : ℕ, ∀ (d n : ℕ) (ε : ℝ), d₁ ≤ d → 1 ≤ n → 0 < ε → ε ≤ 1 / 2 →
        (((⌊(4 + 4 * ε) * (d : ℝ)⌋₊ + 1 : ℕ) : ℝ) ^ n) ≤
          (d : ℝ) ^ ((1 + δ) * (n : ℝ)) := by
  obtain ⟨c₁, c₂, d₀, hc₁, hd₀, hA⟩ := analysis
  refine ⟨c₁, c₂, d₀, hc₁, ?_, size_clause⟩
  let inst : Thm12Params d₀ → DSInstance := fun P =>
    ⟨P.p, P.n, P.d, P.p - 1, ⌊(4 + 4 * P.ε) * (P.d : ℝ)⌋₊, 0⟩
  let α : Type := Σ P : Thm12Params d₀, {a : Fin P.n → ℕ // ∀ j, a j ≤ P.p - 1}
  let ea : α → List Bool := fun x => inputWord (inst x.1) x.2.1
  let κ : α → ℕ := fun x => kfW (ea x)
  let out : α → List Bool := fun x => fW (ea x, List.replicate (2 ^ κ x) ())
  obtain ⟨C, M, hM⟩ := FptBridge.fpt_of_poly ea κ out kfW poly_kfW (fun _ => rfl) fW poly_fW
    (fun _ => rfl)
  refine ⟨M, Polynomial.C (C * 40 ^ C) * Polynomial.X ^ (3 * C), 3, ?_⟩
  intro P
  have hd1 : 1 ≤ P.d := P.hd
  have hdd₀ : d₀ ≤ P.d := P.hd₀
  have ht4 : 4 * P.d ≤ ⌊(4 + 4 * P.ε) * (P.d : ℝ)⌋₊ := by
    apply Nat.le_floor
    have : (0 : ℝ) ≤ 4 * P.ε * P.d := by
      have := P.hε; positivity
    push_cast; nlinarith
  refine ⟨?_, ?_⟩
  · apply encoding_circuits
    · show P.d ≤ ⌊(4 + 4 * P.ε) * (P.d : ℝ)⌋₊; omega
    · show 5 ≤ (⌊(4 + 4 * P.ε) * (P.d : ℝ)⌋₊ + 1) ^ P.n
      have h1 : 5 ≤ ⌊(4 + 4 * P.ε) * (P.d : ℝ)⌋₊ + 1 := by omega
      calc 5 ≤ ⌊(4 + 4 * P.ε) * (P.d : ℝ)⌋₊ + 1 := h1
        _ = (⌊(4 + 4 * P.ε) * (P.d : ℝ)⌋₊ + 1) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) P.hn
  intro a ha
  obtain ⟨hterm, hDp, hQ⟩ := hA P.p P.d P.ε P.hp P.hp2 hdd₀ P.hε P.hε2
  obtain ⟨hκ, idx, e, hdecodes, hlen, hout⟩ := mn_point.{u} (inst P) P.hp hd1 rfl rfl _ a ha hterm hDp hQ
  refine ⟨idx, e, C * 2 ^ (C * κ ⟨P, a, ha⟩) * ((ea ⟨P, a, ha⟩).length + 1) ^ C, hdecodes, hlen, ?_, ?_⟩
  · have hκ' : κ ⟨P, a, ha⟩ = Nat.size (nprod P.d ⌊(4 + 4 * P.ε) * (P.d : ℝ)⌋₊ (P.p - 1)
        (Nat.size (P.p - 1) + 2 * Nat.size P.d)) := hκ
    rw [hκ']
    have hBp : (inst P).B < (inst P).p := by
      show P.p - 1 < P.p
      have := P.hp.two_le; omega
    exact mn_time (inst P) a ha hBp _ (mn_nprod_pos _ _ _ _) _ hQ C
  · have h := hM ⟨P, a, ha⟩
    have hout' : out ⟨P, a, ha⟩ = outputWord (inst P) idx e := hout
    rw [hout'] at h
    exact h
end PEDS
universe u
open PolyEvalDS.LargeChar in
theorem solution :
    ∃ (c₁ c₂ : ℝ) (d₀ : ℕ), 0 < c₁ ∧
      IsDatastructureFamily.{u} (ι := Thm12Params d₀)
        (fun P => ⟨P.p, P.n, P.d, P.p - 1, ⌊(4 + 4 * P.ε) * (P.d : ℝ)⌋₊, 0⟩)
        (fun P => (c₁ * (P.d : ℝ)) ^
            (Real.logb 2 (Real.log (Real.log P.p)) + Real.logb 2 (Real.log P.d) -
              Real.logb 2 P.ε + c₂) *
          Real.log P.p) ∧
      ∀ δ : ℝ, 0 < δ → ∃ d₁ : ℕ, ∀ (d n : ℕ) (ε : ℝ), d₁ ≤ d → 1 ≤ n → 0 < ε → ε ≤ 1 / 2 →
        (((⌊(4 + 4 * ε) * (d : ℝ)⌋₊ + 1 : ℕ) : ℝ) ^ n) ≤
          (d : ℝ) ^ ((1 + δ) * (n : ℝ)) := PEDS.main_thm.{u}
