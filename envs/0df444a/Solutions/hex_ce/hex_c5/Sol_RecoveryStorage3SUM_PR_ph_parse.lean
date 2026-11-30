-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.ph_parse
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:14.405095+00:00
-- url     : https://prove2.me/submissions/63e7c3ff-5ad1-48e9-b8d9-56ed8cbfcb59

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RS3_PR1

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

variable {w : ℕ} {E : Env}

abbrev nv (w : ℕ) (a : ℕ) : BitVec w := iv w (a : ℤ)

theorem nv_toInt {a : ℕ} (h : (a : ℤ) < 2 ^ (w - 1)) : (nv w a).toInt = a :=
  toInt_iv_nat (by positivity) h

theorem nv_toNat {a : ℕ} (h : (a : ℤ) < 2 ^ (w - 1)) : (nv w a).toNat = a := by
  have hw : (2 : ℤ) ^ (w - 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le w 1)
  rw [toNat_iv (by positivity) (by linarith)]; simp

theorem nv_nonneg {a : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) : 0 ≤ (nv w a).toInt := by
  rw [nv_toInt ha]; positivity

theorem natv {A : St w} {x : Fin NV} {a : ℕ} (h : A.v x = nv w a) (ha : (a : ℤ) < 2 ^ (w - 1)) :
    A.nat x = a := by
  unfold St.nat; rw [h, nv_toInt ha]; simp

theorem r_setc (x : Fin NV) (k : ℤ) (A : St w) (c : ℕ) :
    Runs E (.setc x k) A c (cC k) (fun B d => B = A.setv x (BitVec.ofInt w k) ∧ d = c) :=
  Runs.prim (HExec.setc x k A c)

theorem r_mov (x y : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.mov x y) A c 2 (fun B d => B = A.setv x (A.v y) ∧ d = c) :=
  Runs.prim (HExec.mov x y A c)

theorem r_add (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.add x y z) A c 1 (fun B d => B = A.setv x (A.v y + A.v z) ∧ d = c) :=
  Runs.prim (HExec.add x y z A c)

theorem r_sub (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.sub x y z) A c 1 (fun B d => B = A.setv x (A.v y - A.v z) ∧ d = c) :=
  Runs.prim (HExec.sub x y z A c)

theorem r_mul (x y z : Fin NV) (A : St w) (c : ℕ) :
    Runs E (.mul x y z) A c 1 (fun B d => B = A.setv x (A.v y * A.v z) ∧ d = c) :=
  Runs.prim (HExec.mul x y z A c)

theorem r_aget (x : Fin NV) (t : Fin NA) (i : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v i = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) (hW : Win w k) :
    Runs E (.aget x t i) A c 30 (fun B d => B = A.setv x (A.a t k) ∧ d = c) := by
  have h0 : 0 ≤ (A.v i).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat i = k := natv hi hk
  have := HExec.aget (E := E) x t i A c h0 (by rw [hn]; exact hW)
  rw [hn] at this
  exact (Runs.prim this).mono (cA_le t) (fun _ _ h => h)

theorem r_aset (t : Fin NA) (i y : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v i = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) (hW : Win w k) :
    Runs E (.aset t i y) A c 30 (fun B d => B = A.seta t k (A.v y) ∧ d = c) := by
  have h0 : 0 ≤ (A.v i).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat i = k := natv hi hk
  have := HExec.aset (E := E) t i y A c h0 (by rw [hn]; exact hW)
  rw [hn] at this
  exact (Runs.prim this).mono (cA_le t) (fun _ _ h => h)

theorem r_eget (x p : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v p = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) :
    Runs E (.eget x p) A c 1 (fun B d => B = A.setv x (A.e k) ∧ d = c) := by
  have h0 : 0 ≤ (A.v p).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat p = k := natv hi hk
  have := HExec.eget (E := E) x p A c h0
  rw [hn] at this
  exact Runs.prim this

theorem r_eset (p y : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v p = nv w k) (hk : (k : ℤ) < 2 ^ (w - 1)) :
    Runs E (.eset p y) A c 1 (fun B d => B = A.sete k (A.v y) ∧ d = c) := by
  have h0 : 0 ≤ (A.v p).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat p = k := natv hi hk
  have := HExec.eset (E := E) p y A c h0
  rw [hn] at this
  exact Runs.prim this

theorem Runs.bind' {s1 s2 : HS} {A A1 : St w} {c c1 k1 k2 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s1 A c k1 (fun B d => B = A1 ∧ d = c1)) (h2 : Runs E s2 A1 c1 k2 P)
    (hk : k1 + k2 ≤ k) : Runs E (.seq s1 s2) A c k P :=
  (Runs.seq h1 (fun _ _ h => h.1 ▸ h.2 ▸ h2)).mono hk (fun _ _ h => h)

theorem Runs.last {s : HS} {A A1 : St w} {c c1 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s A c k (fun B d => B = A1 ∧ d = c1)) (hP : P A1 c1) : Runs E s A c k P :=
  h1.mono le_rfl (fun _ _ h => h.1 ▸ h.2 ▸ hP)

theorem w_lt {w : ℕ} (h : 16 ≤ w) : (w : ℤ) < 2 ^ (w - 1) := by
  have h1 := Nat.lt_two_pow_self (n := w - 2)
  have h2 : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
    rw [← pow_succ']; congr 1; omega
  exact_mod_cast (show w < 2 ^ (w - 1) by omega)

theorem vi_eq {A : St w} {x : Fin NV} {z : ℤ} (h : (A.v x).toInt = z) : A.v x = iv w z := by
  rw [← h, iv_toInt]

end RS3_PR1

namespace RS3_PR1
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.PR

def inArr (t : Fin NA) (i n cv one x p base : Fin NV) : HS :=
  forLoop i n cv one (.seq (.add p base i) (.seq (.eget x p) (.aset t i x)))

theorem inArr_runs {w : ℕ} {E : Env} (t : Fin NA) (i n cv one x p base : Fin NV)
    (hd : [i, n, cv, one, x, p, base].Nodup)
    (N B0 : ℕ) (hN : ((B0 + N : ℕ) : ℤ) < 2 ^ (w - 1)) (hW : Win w N) (A : St w) (c : ℕ)
    (hn : (A.v n).toInt = N) (hb : A.v base = nv w B0) :
    Runs E (inArr t i n cv one x p base) A c (N * 39 + 12) (fun A' c' =>
      c' = c ∧ A'.e = A.e ∧ (∀ s, s ≠ t → A'.a s = A.a s) ∧
      (∀ l, A'.a t l = if l < N then A.e (B0 + l) else A.a t l) ∧
      (∀ z, z ≠ i → z ≠ cv → z ≠ one → z ≠ x → z ≠ p → A'.v z = A.v z)) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hin, hicv, hione, hix, hip, hib⟩, ⟨hncv, hnone, hnx, hnp, hnb⟩, ⟨hcvone, hcvx, hcvp, hcvb⟩,
    ⟨honex, honep, honeb⟩, ⟨hxp, hxb⟩, hpb, -⟩ := hd
  let Inv : ℕ → St w → ℕ → Prop := fun k B d =>
    d = c ∧ B.e = A.e ∧ (∀ s, s ≠ t → B.a s = A.a s) ∧
      (∀ l, B.a t l = if l < k then A.e (B0 + l) else A.a t l) ∧
      (∀ z, z ≠ i → z ≠ cv → z ≠ one → z ≠ x → z ≠ p → B.v z = A.v z)
  have hN' : (N : ℤ) < 2 ^ (w - 1) := lt_of_le_of_lt (by push_cast; omega) hN
  have H := forLoop_runs (E := E) i n cv one hin hicv hione hncv hnone hcvone
    (.seq (.add p base i) (.seq (.eget x p) (.aset t i x))) N 32 hN' Inv ?_ ?_ A c
    ⟨rfl, rfl, fun _ _ => rfl, fun l => by simp, fun _ _ _ _ _ _ => rfl⟩ hn
  · refine H.mono (by omega) ?_
    rintro B d ⟨hI, -⟩; exact hI
  · rintro k B d y u hy ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, fun z a b e f g => ?_⟩
    simp only [St.setv_v]
    rw [if_neg (by rintro rfl; rcases hy with rfl | rfl | rfl <;> contradiction)]
    exact h5 z a b e f g
  · intro k hk B d ⟨h1, h2, h3, h4, h5⟩ hi _ _
    have hki : B.v i = nv w k := vi_eq hi
    have hk' : (k : ℤ) < 2 ^ (w - 1) := by omega
    have hWk : Win w k := hW.mono hk.le
    have hBk : (B0 + k : ℕ) < (2 : ℤ) ^ (w - 1) := lt_of_le_of_lt (by push_cast; omega) hN
    have hB1p : (B.setv p (B.v base + B.v i)).v p = nv w (B0 + k) := by
      simp only [St.setv_v, if_true]
      rw [hki, h5 base (Ne.symm hib) (Ne.symm hcvb) (Ne.symm honeb) (Ne.symm hxb) (Ne.symm hpb), hb]
      simp only [nv, ← iv_add]; push_cast; rfl
    have hB2i : ((B.setv p (B.v base + B.v i)).setv x ((B.setv p (B.v base + B.v i)).e (B0 + k))).v i
        = nv w k := by
      simp only [St.setv_v, if_neg hix, if_neg hip]; exact hki
    refine Runs.bind' (r_add p base i B d) (Runs.bind' (r_eget x p _ d hB1p hBk)
      (Runs.last (r_aset t i x _ d hB2i hk' hWk) ?_) le_rfl) (by omega)
    refine ⟨⟨h1, by simp [h2], fun s hs => ?_, fun l => ?_, fun z a b e f g => ?_⟩, ?_, ?_, ?_⟩
    · funext l; simp only [St.seta_a, St.setv_a, hs, false_and, if_false]; rw [h3 s hs]
    · simp only [St.seta_a, St.setv_a, true_and, St.setv_v, if_true, St.setv_e, h2, h4]
      by_cases hl : l = k
      · subst hl; rw [if_pos rfl, if_pos (by omega)]
      · rw [if_neg hl]
        by_cases hlk : l < k
        · rw [if_pos hlk, if_pos (by omega)]
        · rw [if_neg hlk, if_neg (by omega)]
    · simp only [St.seta_v, St.setv_v, if_neg g, if_neg f]; exact h5 z a b e f g
    · simp only [St.seta_v, St.setv_v, if_neg hix, if_neg hip]
    · simp only [St.seta_v, St.setv_v, if_neg hnx, if_neg hnp]
    · simp only [St.seta_v, St.setv_v, if_neg honex, if_neg honep]

end RS3_PR1

namespace RS3_PR1
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.PR

/-! ### input copy -/

def parseIn : HS :=
  .seq (.setc 16 0) (.seq (.eget vN 16) (.seq (.setc 25 1) (.seq (inArr aAS 20 vN 21 22 23 24 25)
    (.seq (.add 26 25 vN) (inArr aBS 20 vN 21 22 23 24 26)))))

theorem parseIn_runs {w : ℕ} {E : Env} (as bs : List ℤ) (hbl : bs.length = as.length)
    (hW : Win w (as.length + 2)) (c : ℕ) :
    Runs E parseIn (St.init (loadWords w (prepInput as bs))) c (80 * as.length + 40)
      (fun B d => d = c ∧ B.e = (St.init (loadWords w (prepInput as bs))).e ∧
        B.v vN = nv w as.length ∧
        (∀ i, i < as.length → B.a aAS i = iv w (as.getD i 0)) ∧
        (∀ i, i < as.length → B.a aBS i = iv w (bs.getD i 0))) := by
  set n := as.length with hn
  set A0 := St.init (loadWords w (prepInput as bs)) with hA0
  have hW' : (100 + 32 * (n + 2) + 32 : ℤ) ≤ 2 ^ (w - 1) := by unfold Win at hW; exact_mod_cast hW
  have he : ∀ k : ℕ, A0.e k = iv w ((prepInput as bs).getD k 0) := fun k => loadWords_nat w _ k
  have hz : (0 : ℤ) < 2 ^ (w - 1) := by positivity
  set A1 := (A0.setv 16 (BitVec.ofInt w 0)).setv vN (A0.e 0) with hA1
  set A2 := A1.setv 25 (BitVec.ofInt w 1) with hA2
  have hA2n : A2.v vN = nv w n := by
    simp only [hA2, hA1, St.setv_v, vN, Fin.isValue, Fin.reduceEq, if_false, if_true, he]
    simp [prepInput, hn]
  have hWn : Win w n := hW.mono (by omega)
  have L1 := inArr_runs (E := E) aAS 20 vN 21 22 23 24 25 (by decide) n 1 (by push_cast; omega) hWn
    A2 c (by rw [hA2n]; exact nv_toInt (by omega)) (by simp [hA2])
  unfold parseIn
  refine Runs.bind' (r_setc _ _ _ _) (Runs.bind' (r_eget vN 16 _ _ (k := 0) (by simp) hz)
    (Runs.bind' (r_setc _ _ _ _) (Runs.seq' (k2 := 1 + (n * 39 + 12)) L1 ?_ le_rfl) le_rfl) le_rfl)
    (by simp only [cC_0, cC_1]; omega)
  rintro A3 d3 ⟨hd3, he3, ha3o, ha3, hv3⟩
  have hA3n : A3.v vN = nv w n := by
    rw [hv3 vN (by decide) (by decide) (by decide) (by decide) (by decide), hA2n]
  have hA3_25 : A3.v 25 = nv w 1 := by
    rw [hv3 25 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hA2]
  set A4 := A3.setv 26 (A3.v 25 + A3.v vN) with hA4
  have hA4n : (A4.v vN).toInt = n := by
    simp only [hA4, St.setv_v, vN, Fin.isValue, Fin.reduceEq, if_false]
    rw [show (0 : Fin NV) = vN from rfl, hA3n]; exact nv_toInt (by omega)
  have hA4_26 : A4.v 26 = nv w (1 + n) := by
    simp only [hA4, St.setv_v, if_true, hA3n, hA3_25, nv, ← iv_add]; push_cast; rfl
  have L2 := inArr_runs (E := E) aBS 20 vN 21 22 23 24 26 (by decide) n (1 + n)
    (by push_cast; omega) hWn A4 d3 hA4n hA4_26
  refine Runs.bind' (r_add 26 25 vN A3 d3) (Runs.mono L2 le_rfl ?_) le_rfl
  rintro A5 d5 ⟨hd5, he5, ha5o, ha5, hv5⟩
  refine ⟨by omega, by rw [he5, hA4, St.setv_e, he3]; rfl, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hv5 vN (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [hA4, St.setv_v, vN, Fin.isValue, Fin.reduceEq, if_false]
    exact hA3n
  · rw [ha5o aAS (by decide), hA4, St.setv_a, ha3, if_pos hi, hA2, St.setv_e, hA1, St.setv_e,
      St.setv_e, he]
    simp only [prepInput]
    rw [show 1 + i = i + 1 by omega, List.getD_cons_succ, List.getD_append _ _ _ _ hi]
  · rw [ha5, if_pos hi, hA4, St.setv_e, he3, hA2, St.setv_e, hA1, St.setv_e, St.setv_e, he]
    simp only [prepInput]
    rw [show 1 + n + i = (n + i) + 1 by omega, List.getD_cons_succ, hn,
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

end RS3_PR1

namespace RS3_PR1
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.PR

/-! ### `w = b · lg n` by doubling -/

def lgPre : HS :=
  .seq (.setc 27 1) (.seq (.setc 28 0) (.seq (.setc 29 3) (.seq (.add 29 29 vN) (.seq (.setc 31 1)
    (.seq (.add 30 27 27) (.sub 30 30 29))))))

def lgBody : HS := .seq (.add 27 27 27) (.seq (.add 28 28 31) (.seq (.add 30 27 27) (.sub 30 30 29)))

def lgPost (b : ℕ) : HS := .seq (.setc 32 b) (.seq (.add 28 28 31) (.mul vWH 32 28))

def lgHS (b : ℕ) : HS := .seq lgPre (.seq (.loop 30 lgBody) (lgPost b))

theorem toInt_small {w : ℕ} {z : ℤ} (h1 : -(2 ^ (w - 1) : ℤ) ≤ z) (h2 : z < 2 ^ (w - 1))
    (hw : 1 ≤ w) : (iv w z).toInt = z := by
  have : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  exact toInt_iv (by omega) (by omega)

theorem lgHS_runs {w : ℕ} {E : Env} (b n : ℕ) (B : St w) (c : ℕ) (hw : 16 ≤ w)
    (hb : ((b * (Nat.log 2 (n + 2) + 1) : ℕ) : ℤ) < 2 ^ (w - 1))
    (hn : (4 * n + 8 : ℤ) < 2 ^ (w - 1)) (hBn : B.v vN = nv w n) :
    Runs E (lgHS b) B c (9 * n + 60 + cC b) (fun B' d => d = c ∧ B'.a = B.a ∧ B'.e = B.e ∧
      B'.v vN = B.v vN ∧ B'.v 31 = iv w 1 ∧ B'.v vWH = nv w (b * (Nat.log 2 (n + 2) + 1))) := by
  have hw1 : 1 ≤ w := by omega
  set B1 := ((((((B.setv 27 (BitVec.ofInt w 1)).setv 28 (BitVec.ofInt w 0)).setv 29
    (BitVec.ofInt w 3)).setv 29 (BitVec.ofInt w 3 + B.v vN)).setv 31 (BitVec.ofInt w 1)).setv 30
    (BitVec.ofInt w 1 + BitVec.ofInt w 1)).setv 30
    (BitVec.ofInt w 1 + BitVec.ofInt w 1 - (BitVec.ofInt w 3 + B.v vN)) with hB1
  have hpre : Runs E lgPre B c 30 (fun B' d => B' = B1 ∧ d = c) := by
    unfold lgPre
    refine Runs.bind' (r_setc _ _ _ _) (Runs.bind' (r_setc _ _ _ _) (Runs.bind' (r_setc _ _ _ _)
      (Runs.bind' (r_add _ _ _ _ _) (Runs.bind' (r_setc _ _ _ _) (Runs.bind' (r_add _ _ _ _ _)
      (Runs.last (r_sub _ _ _ _ _) ?_) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) ?_
    · refine ⟨?_, rfl⟩
      simp only [hB1]
      congr 1 <;> simp
    · have : cC 3 ≤ 10 := by decide
      simp only [cC_0, cC_1]; omega
  have hB1_29 : B1.v 29 = nv w (n + 3) := by
    simp only [hB1, St.setv_v, Fin.isValue, Fin.reduceEq, if_false, if_true, hBn, nv, ← iv_add]
    push_cast; ring_nf
  have hB1_31 : B1.v 31 = iv w 1 := by simp [hB1]
  -- loop
  let Inv : St w → ℕ → Prop := fun D d => d = c ∧ D.a = B.a ∧ D.e = B.e ∧
    (∀ y : Fin NV, y ≠ 27 → y ≠ 28 → y ≠ 30 → D.v y = B1.v y) ∧
    ∃ j : ℕ, D.v 27 = nv w (2 ^ j) ∧ D.v 28 = nv w j ∧ 2 ^ j ≤ n + 2 ∧
      D.v 30 = iv w (2 * 2 ^ j - (n + 3))
  have hInv0 : Inv B1 c := by
    refine ⟨rfl, rfl, rfl, fun y _ _ _ => rfl, 0, by simp [hB1], by simp [hB1], by simp, ?_⟩
    simp only [hB1, St.setv_v, if_true, hBn, nv, ← iv_add, ← iv_sub]
    congr 1; push_cast; ring
  have hstep : ∀ D d, Inv D d → (D.v 30).toInt < 0 →
      Runs E lgBody D d 4 (fun D' d' => Inv D' d' ∧ (n + 2 - (D'.v 28).toInt.toNat) <
        (n + 2 - (D.v 28).toInt.toNat)) := by
    rintro D d ⟨hd, ha, he, hv, j, h27, h28, hj, h30⟩ hneg
    have hjlt : j < 2 ^ j := Nat.lt_two_pow_self
    have hpow : (2 ^ j : ℤ) ≤ n + 2 := by exact_mod_cast hj
    have h30' : (D.v 30).toInt = 2 * 2 ^ j - (n + 3) := by
      rw [h30]; exact toInt_small (by push_cast at hpow ⊢; nlinarith) (by nlinarith) hw1
    rw [h30'] at hneg
    have hj1 : 2 ^ (j + 1) ≤ n + 2 := by
      have : (2 ^ (j + 1) : ℤ) ≤ n + 2 := by rw [pow_succ]; linarith
      exact_mod_cast this
    have h29 : D.v 29 = nv w (n + 3) := by
      rw [hv 29 (by decide) (by decide) (by decide), hB1_29]
    have h31 : D.v 31 = iv w 1 := by rw [hv 31 (by decide) (by decide) (by decide), hB1_31]
    unfold lgBody
    refine Runs.bind' (r_add _ _ _ _ _) (Runs.bind' (r_add _ _ _ _ _) (Runs.bind' (r_add _ _ _ _ _)
      (Runs.last (r_sub _ _ _ _ _) ?_) le_rfl) le_rfl) le_rfl
    have e27 : D.v 27 + D.v 27 = nv w (2 ^ (j + 1)) := by
      rw [h27]; simp only [nv, ← iv_add]; push_cast; ring_nf
    have e28 : D.v 28 + D.v 31 = nv w (j + 1) := by
      rw [h28, h31]; simp only [nv, ← iv_add]; push_cast; ring_nf
    refine ⟨⟨hd, ha, he, fun y h1 h2 h3 => ?_, j + 1, ?_, ?_, hj1, ?_⟩, ?_⟩
    · simp only [St.setv_v, if_neg h1, if_neg h2, if_neg h3]; exact hv y h1 h2 h3
    · simp only [St.setv_v, Fin.isValue, Fin.reduceEq, if_false, if_true, e27]
    · simp only [St.setv_v, Fin.isValue, Fin.reduceEq, if_false, if_true, e28]
    · simp only [St.setv_v, Fin.isValue, Fin.reduceEq, if_false, if_true, e27, h29, nv, ← iv_add,
        ← iv_sub]
      congr 1; push_cast; ring
    · simp only [St.setv_v, Fin.isValue, Fin.reduceEq, if_false, if_true, e28]
      rw [h28, nv_toInt (by push_cast; omega), nv_toInt (by push_cast; omega)]
      simp only [Int.toNat_natCast]; omega
  have hL := hloop_while (E := E) 30 lgBody Inv (fun D => n + 2 - (D.v 28).toInt.toNat) 4 hstep
    B1 c hInv0
  have hμ : n + 2 - (B1.v 28).toInt.toNat = n + 2 := by simp [hB1]
  rw [hμ] at hL
  unfold lgHS
  refine Runs.bind' hpre (Runs.seq' (k2 := cC b + 2) hL ?_ le_rfl) (by omega)
  rintro D d ⟨⟨hd, ha, he, hv, j, h27, h28, hj, h30⟩, hneg⟩
  have hpow : (2 ^ j : ℤ) ≤ n + 2 := by exact_mod_cast hj
  have h30' : (D.v 30).toInt = 2 * 2 ^ j - (n + 3) := by
    have : (0 : ℤ) < 2 ^ j := by positivity
    rw [h30]; exact toInt_small (by linarith) (by linarith) hw1
  rw [h30'] at hneg
  have hlog : Nat.log 2 (n + 2) = j := by
    apply Nat.log_eq_of_pow_le_of_lt_pow hj
    have : (n + 2 : ℤ) < 2 ^ (j + 1) := by rw [pow_succ]; linarith
    exact_mod_cast this
  have h31 : D.v 31 = iv w 1 := by rw [hv 31 (by decide) (by decide) (by decide), hB1_31]
  unfold lgPost
  refine Runs.bind' (r_setc _ _ _ _) (Runs.bind' (r_add _ _ _ _ _) (Runs.last (r_mul _ _ _ _ _) ?_)
    le_rfl) le_rfl
  refine ⟨hd, ha, he, ?_, ?_, ?_⟩
  · simp only [St.setv_v, vN, vWH, Fin.isValue, Fin.reduceEq, if_false]
    rw [hv 0 (by decide) (by decide) (by decide)]
    simp [hB1]
  · simp only [St.setv_v, vWH, Fin.isValue, Fin.reduceEq, if_false]; exact h31
  · simp only [St.setv_v, vWH, Fin.isValue, Fin.reduceEq, if_false, if_true, h28, h31, hlog]
    simp only [nv, ← iv_add, ← iv_mul]; push_cast; ring_nf

end RS3_PR1

namespace RS3_PR1
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.PR

/-! ### brute flag `n ≤ n0` by a saturating countdown unrolled `n0 + 1` times -/

def stepBR : HS := .ite 33 .skip (.sub 33 33 31)

def repS : ℕ → HS
  | 0 => .skip
  | k + 1 => .seq stepBR (repS k)

def brHS (n0 : ℕ) : HS :=
  .seq (.mov 33 vN) (.seq (repS (n0 + 1)) (.ite 33 (.setc vBR (-1)) (.setc vBR 0)))

theorem repS_free : ∀ k, (repS k).EvalFree
  | 0 => trivial
  | k + 1 => ⟨⟨trivial, trivial⟩, repS_free k⟩

theorem repS_runs {w : ℕ} {E : Env} (hw : 1 ≤ w) (k : ℕ) : ∀ (B : St w) (c : ℕ) (z : ℤ), -1 ≤ z →
    z < 2 ^ (w - 1) → B.v 33 = iv w z → B.v 31 = iv w 1 →
    Runs E (repS k) B c (6 * k) (fun B' c' => c' = c ∧ B'.v 33 = iv w (max (z - k) (-1)) ∧
      (∀ y, y ≠ 33 → B'.v y = B.v y) ∧ B'.a = B.a ∧ B'.e = B.e) := by
  induction k with
  | zero =>
    intro B c z hz1 hz2 h33 _
    refine Runs.done ⟨rfl, ?_, fun _ _ => rfl, rfl, rfl⟩
    rw [h33]; congr 1; push_cast; omega
  | succ k ih =>
    intro B c z hz1 hz2 h33 h31
    have hpos : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by norm_num)
    have hzt : (B.v 33).toInt = z := by rw [h33]; exact toInt_small (by omega) hz2 hw
    unfold repS stepBR
    by_cases hz : z < 0
    · have hz' : z = -1 := by omega
      refine Runs.seq' (Runs.iteT' (by rw [hzt]; exact hz) (Runs.skip B c)) ?_ (k2 := 6 * k)
        (by omega)
      rintro B1 c1 ⟨rfl, rfl⟩
      refine Runs.mono (ih B1 c1 z hz1 hz2 h33 h31) le_rfl ?_
      rintro B' c' ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, ?_, h3, h4, h5⟩
      rw [h2]; congr 1; push_cast; omega
    · refine Runs.seq' (Runs.iteF' (by rw [hzt]; exact hz) (r_sub 33 33 31 B c)) ?_ (k2 := 6 * k)
        (by omega)
      rintro B1 c1 ⟨rfl, rfl⟩
      have h1' : (B.setv 33 (B.v 33 - B.v 31)).v 33 = iv w (z - 1) := by
        simp only [St.setv_v, if_true, h33, h31, ← iv_sub]
      refine Runs.mono (ih _ _ (z - 1) (by omega) (by omega) h1' (by simp [h31])) le_rfl ?_
      rintro B' c' ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, ?_, fun y hy => ?_, h4, h5⟩
      · rw [h2]; congr 1; push_cast; omega
      · rw [h3 y hy]; simp [hy]

theorem brHS_runs {w : ℕ} {E : Env} (hw : 1 ≤ w) (n0 n : ℕ) (B : St w) (c : ℕ)
    (hn : (n : ℤ) < 2 ^ (w - 1)) (hBn : B.v vN = nv w n) (h31 : B.v 31 = iv w 1) :
    Runs E (brHS n0) B c (6 * n0 + 30) (fun B' d => d = c ∧ B'.a = B.a ∧ B'.e = B.e ∧
      (∀ y, y ≠ 33 → y ≠ vBR → B'.v y = B.v y) ∧
      (B'.v vBR).toInt = if n ≤ n0 then -1 else 0) := by
  have h33 : (B.setv 33 (B.v vN)).v 33 = iv w n := by simp [hBn]
  have hR := repS_runs (E := E) hw (n0 + 1) (B.setv 33 (B.v vN)) c n (by omega) hn h33
    (by simp [h31])
  unfold brHS
  refine Runs.bind' (r_mov 33 vN B c) (Runs.seq' (k2 := 11) hR ?_ le_rfl) (by omega)
  rintro B2 d2 ⟨hd2, h2_33, h2v, h2a, h2e⟩
  have hpos : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by norm_num)
  have ht : (B2.v 33).toInt = max ((n : ℤ) - (n0 + 1 : ℕ)) (-1) := by
    rw [h2_33]; exact toInt_small (by omega) (by omega) hw
  have hfr : ∀ y, y ≠ 33 → y ≠ vBR → ∀ u, (B2.setv vBR u).v y = B.v y := by
    intro y h1 h2 u; rw [St.setv_v, if_neg h2, h2v y h1]; simp [h1]
  refine Runs.mono (Runs.ite (x := 33) (ka := cC (-1)) (kb := cC 0) ?_ ?_) (by simp [cC_m1, cC_0])
    (fun _ _ h => h)
  · intro hneg
    refine Runs.last (r_setc vBR (-1) B2 d2) ⟨hd2, h2a, h2e, fun y h1 h2 => hfr y h1 h2 _, ?_⟩
    rw [ht] at hneg
    rw [if_pos (by omega)]
    simp only [St.setv_v, if_true]
    exact toInt_small (by omega) (by omega) hw
  · intro hneg
    refine Runs.last (r_setc vBR 0 B2 d2) ⟨hd2, h2a, h2e, fun y h1 h2 => hfr y h1 h2 _, ?_⟩
    rw [ht] at hneg
    rw [if_neg (by omega)]
    simp

end RS3_PR1

namespace RS3_PR1
open RecoveryStorage3SUM.PR

theorem le_bigI (cfg : VCfg) (n : ℕ) : n + 2 ≤ bigI cfg n := by
  unfold bigI
  have h1 : 1 ≤ (cfg.cJ + cfg.cK + cfg.cA + 12) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h2 : n + 2 ≤ (n + 2) ^ 10 := Nat.le_self_pow (by norm_num) _
  nlinarith

end RS3_PR1

namespace RS3_PR1
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.PR

def parseHS (b n0 : ℕ) : HS := .seq parseIn (.seq (lgHS b) (brHS n0))

theorem parseHS_free (b n0 : ℕ) : (parseHS b n0).EvalFree := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [parseIn, inArr, lgHS, lgPre, lgBody, lgPost, brHS, stepBR, forLoop, HS.EvalFree, repS_free]

theorem parse_main (X : PCtx) (hG : X.Good) :
    Runs X.E (parseHS X.b X.cfg.n0) (St.init (loadWords X.w (prepInput X.as X.bs))) 0
      (80 * X.n + 40 + (9 * X.n + 60 + cC X.b) + (6 * X.cfg.n0 + 30))
      (fun A c => X.S_in A ∧ X.ExtInit A ∧ c = 0) := by
  have hw : 16 ≤ X.w := hG.2.1.1
  have hnn : X.n = X.as.length := rfl
  have hbl : X.bs.length = X.as.length := hG.1.bs_length
  have hbig := le_bigI X.cfg X.n
  have hW2 : Win X.w (X.as.length + 2) := hG.2.1.2.2.1.mono (by omega)
  have hW' : (100 + 32 * (X.as.length + 2) + 32 : ℤ) ≤ 2 ^ (X.w - 1) := by
    unfold Win at hW2; exact_mod_cast hW2
  have hwl := w_lt hw
  have hHz : (8 * X.H * (X.n + 2) ^ X.kp : ℤ) < 2 ^ (X.w - 2) := by exact_mod_cast hG.2.1.2.1
  have hp : (2 : ℤ) ^ (X.w - 2) ≤ 2 ^ (X.w - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hbd : ∀ x, x ∈ X.as ∨ x ∈ X.bs → (iv X.w x).toInt = x := by
    intro x hx
    have hx1 : |x| ≤ (X.H : ℤ) * ((X.n : ℤ) + 2) ^ X.kp := by
      rcases hx with hx | hx
      · exact hG.1.as_bounded x hx
      · exact hG.1.bs_bounded x hx
    have h0 : (0 : ℤ) ≤ (X.H : ℤ) * ((X.n : ℤ) + 2) ^ X.kp := by positivity
    have h2 := abs_le.mp hx1
    exact toInt_small (by linarith) (by linarith) (by omega)
  unfold parseHS
  refine Runs.seq' (k2 := (9 * X.n + 60 + cC X.b) + (6 * X.cfg.n0 + 30))
    (parseIn_runs (E := X.E) X.as X.bs hbl hW2 0) ?_ (by omega)
  rintro B d ⟨hd, he, hBn, hAS, hBS⟩
  refine Runs.seq' (lgHS_runs X.b X.as.length B d hw (by unfold PCtx.w wordWidth at hwl; exact_mod_cast hwl) (by omega) hBn) ?_ (k2 := 6 * X.cfg.n0 + 30)
    le_rfl
  rintro B2 d2 ⟨hd2, ha2, he2, hv2n, h231, hWH⟩
  refine Runs.mono (brHS_runs (by omega) X.cfg.n0 X.as.length B2 d2 (by omega) (hv2n ▸ hBn) h231)
    le_rfl ?_
  rintro B3 d3 ⟨hd3, ha3, he3, hv3, hBR⟩
  have hB3n : B3.v vN = nv X.w X.as.length := by
    rw [hv3 vN (by decide) (by decide), hv2n, hBn]
  have hB3w : B3.v vWH = nv X.w (X.b * (Nat.log 2 (X.as.length + 2) + 1)) := by
    rw [hv3 vWH (by decide) (by decide), hWH]
  refine ⟨⟨?_, ?_, fun i hi => ?_, fun i hi => ?_, hBR⟩, fun m => ?_, by omega⟩
  · unfold VI; rw [hB3n]; exact nv_toInt (by omega)
  · unfold VI; rw [hB3w]; exact nv_toInt (by unfold PCtx.w wordWidth at hwl; exact_mod_cast hwl)
  · rw [ha3, ha2, zero_add, hAS i hi]
    exact hbd _ (Or.inl (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi))
  · rw [ha3, ha2, zero_add, hBS i (by omega)]
    exact hbd _ (Or.inr (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi))
  · rw [he3, he2, he]; rfl

end RS3_PR1

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR

theorem solution (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    Runs X.E ph (St.init (loadWords X.w (prepInput X.as X.bs))) 0 (κ * X.sh0)
      (fun A c => X.S_in A ∧ X.ExtInit A ∧ c = 0) := by
  refine ⟨RS3_PR1.parseHS S.b S.cfg.n0, RS3_PR1.parseHS_free _ _, 200 + cC S.b + 6 * S.cfg.n0,
    fun X hS hG => ?_⟩
  subst hS
  refine Runs.mono (RS3_PR1.parse_main X hG) ?_ (fun _ _ h => h)
  show 80 * X.n + 40 + (9 * X.n + 60 + cC X.b) + (6 * X.cfg.n0 + 30) ≤
    (200 + cC X.b + 6 * X.cfg.n0) * (X.n + 1)
  have : (200 + cC X.b + 6 * X.cfg.n0) * (X.n + 1) =
      (200 + cC X.b + 6 * X.cfg.n0) * X.n + (200 + cC X.b + 6 * X.cfg.n0) := by ring
  have h2 : 200 * X.n ≤ (200 + cC X.b + 6 * X.cfg.n0) * X.n := Nat.mul_le_mul_right _ (by omega)
  omega
