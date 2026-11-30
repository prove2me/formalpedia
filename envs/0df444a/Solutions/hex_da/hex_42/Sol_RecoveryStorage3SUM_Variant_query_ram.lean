-- Prove2me | solution 1 for RecoveryStorage3SUM.Variant.query_ram
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:16.227743+00:00
-- url     : https://prove2.me/submissions/df83d684-b0df-4431-9377-46527b312337

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2
import Theorems.hex_0d.hex_4e.Thm_RecoveryStorage3SUM_FN_fn_query
import Theorems.hex_5e.hex_69.Thm_RecoveryStorage3SUM_QR_ph_hdr
import Theorems.hex_b2.hex_53.Thm_RecoveryStorage3SUM_QR_ph_brute
import Theorems.hex_7d.hex_0d.Thm_RecoveryStorage3SUM_QR_ph_scan
import Theorems.hex_5e.hex_f7.Thm_RecoveryStorage3SUM_QR_ph_maps
import Theorems.hex_69.hex_70.Thm_RecoveryStorage3SUM_QR_ph_bk
import Theorems.hex_75.hex_45.Thm_RecoveryStorage3SUM_QR_ph_fft
import Theorems.hex_ea.hex_15.Thm_RecoveryStorage3SUM_QR_ph_tgt
import Theorems.hex_85.hex_33.Thm_RecoveryStorage3SUM_QR_ph_out
import Theorems.hex_df.hex_d4.Thm_RecoveryStorage3SUM_QR_width_ok
import Theorems.hex_26.hex_a5.Thm_RecoveryStorage3SUM_QR_cost_bound

set_option autoImplicit false

namespace RS3_QRG

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR
open Classical

theorem zOf_emb {w : ℕ} (A : St w) : (zOf A).emb w = A := by
  cases A; simp [zOf, ZS.emb]

theorem zskip {E : Env} {w : ℕ} {Z : ZS} {P : ZS → Prop} (h : P Z) : ZRuns E w .skip Z 0 P :=
  fun _ => Runs.done ⟨rfl, Z, rfl, h⟩

theorem setv_ne (Z : ZS) (x y : Fin NV) (u : ℤ) (h : y.val ≠ x.val) : (Z.setv x u).v y = Z.v y := by
  simp [ZS.setv_v, show y ≠ x from fun e => h (congrArg Fin.val e)]

theorem gRun_succ (X : QCtx) (j : ℕ) :
    X.gRun j + 2 + X.cs.length * X.KK * X.LL = X.gRun (j + 1) := by
  unfold QCtx.gRun; ring

theorem modeTag_cases {A : Finset ℤ} {J K L : ℕ} (s : RecoveryStorage3SUM.Variant.Stored A J K L) :
    modeTag s = 0 ∨ modeTag s = 1 ∨ modeTag s = 2 := by
  cases s <;> simp [modeTag]

section glue
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

theorem varsOK_setv (g : ℕ) (Z : ZS) (x : Fin NV) (u : ℤ)
    (hne : ∀ y : Fin NV, y.val < 15 → y.val ≠ x.val) (h : VarsOK X Rl g Z) :
    VarsOK X Rl g (Z.setv x u) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  have e : ∀ y : Fin NV, y.val < 15 → (Z.setv x u).v y = Z.v y :=
    fun y hy => setv_ne Z x y u (hne y hy)
  exact ⟨by rw [e vN (by decide)]; exact h1, by rw [e vW (by decide)]; exact h2,
    by rw [e vQB (by decide)]; exact h3, by rw [e vNA (by decide)]; exact h4,
    by rw [e vNB (by decide)]; exact h5, by rw [e vNC (by decide)]; exact h6,
    by rw [e vJJ (by decide)]; exact h7, by rw [e vKK (by decide)]; exact h8,
    by rw [e vLL (by decide)]; exact h9, by rw [e vTT (by decide)]; exact h10,
    by rw [e vSS (by decide)]; exact h11, by rw [e vMX (by decide)]; exact h12,
    by rw [e vGB (by decide)]; exact h13, by rw [e vUB (by decide)]; exact h14,
    by rw [e vGK (by decide)]; exact h15⟩

theorem runInv_frame (k : ℕ) (Z : ZS) (x : Fin NV) (u : ℤ) (hx : x = vJ ∨ x = vJcv ∨ x = vONE)
    (h : RunInv X Rl runs dr k Z) : RunInv X Rl runs dr k (Z.setv x u) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hne : ∀ y : Fin NV, y.val < 15 → y.val ≠ x.val := by
    rcases hx with rfl | rfl | rfl <;> decide
  exact ⟨varsOK_setv X Rl _ Z x u hne h1, h2, h3, h4⟩

theorem tInv_frame (j k : ℕ) (Z : ZS) (x : Fin NV) (u : ℤ) (hx : x = vI ∨ x = vIcv ∨ x = vONE2)
    (h : TInv X Rl runs dr j k Z) : TInv X Rl runs dr j k (Z.setv x u) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hne : ∀ y : Fin NV, y.val < 15 → y.val ≠ x.val := by
    rcases hx with rfl | rfl | rfl <;> decide
  have h5' : vJ.val ≠ x.val := by rcases hx with rfl | rfl | rfl <;> decide
  have h6' : vONE.val ≠ x.val := by rcases hx with rfl | rfl | rfl <;> decide
  exact ⟨varsOK_setv X Rl _ Z x u hne h1, h2, h3, h4, by rw [setv_ne Z x _ u h5']; exact h5,
    by rw [setv_ne Z x _ u h6']; exact h6, h7, h8⟩

theorem cg_tinv (j : ℕ) (Z : ZS) (h : CgInv X Rl runs dr j Z) : TInv X Rl runs dr j 0 Z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, ?_, h5, h6, h7, h8⟩
  intro i' hi'; rw [h4 i' hi']; simp

theorem tinv_run (j : ℕ) (Z : ZS) (h : TInv X Rl runs dr j X.cs.length Z) :
    RunInv X Rl runs dr (j + 1) Z ∧ Z.v vJ = j ∧ Z.v vJJ = X.JJ ∧ Z.v vONE = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := h
  have hg : X.gRun j + 2 + X.cs.length * X.KK * X.LL = X.gRun (j + 1) := gRun_succ X j
  rw [hg] at h1 h2
  refine ⟨⟨h1, h2, by rw [Nat.succ_mul]; exact h3, ?_⟩, h5, h1.2.2.2.2.2.2.1, h6⟩
  intro i' hi'; rw [h4 i' hi', if_pos hi']

theorem ans_ok (hst : X.st = .ok Rl runs dr) (c : ℤ) :
    X.ans c = true ↔ ∀ j : Fin X.JJ, zPos X Rl runs dr j c := by
  unfold QCtx.ans
  rw [hst]
  simp [RecoveryStorage3SUM.Variant.targetAns, zPos]

theorem runInv_final (hst : X.st = .ok Rl runs dr) (Z : ZS)
    (h : RunInv X Rl runs dr X.JJ Z) : AnsRdy X Z := by
  obtain ⟨h1, -, -, h4⟩ := h
  refine ⟨h1.2.2.2.2.2.1, fun i hi => ?_⟩
  rw [h4 i hi]
  have : (∀ j' : Fin X.JJ, (j' : ℕ) < X.JJ → zPos X Rl runs dr j' (X.cs.getD i 0)) ↔
      X.ans (X.cs.getD i 0) = true := by
    rw [ans_ok X Rl runs dr hst]
    exact ⟨fun H j => H j j.2, fun H j _ => H j⟩
  by_cases hA : X.ans (X.cs.getD i 0) = true
  · rw [if_pos (this.2 hA), if_pos hA]
  · rw [if_neg (fun H => hA (this.1 H)), if_neg hA]

end glue

/-- Fail mode: the answer array is still zero and every answer is `false`. -/
theorem fail_rdy (X : QCtx) (Z : ZS) (h : Hdr X Z) (hm : modeTag X.st = 1) : AnsRdy X Z := by
  obtain ⟨-, ha, -, -, -, -, hnc, -⟩ := h
  refine ⟨hnc, fun i _ => ?_⟩
  have hf : ∀ c, X.ans c = false := by
    intro c
    unfold QCtx.ans
    revert hm
    cases X.st <;> simp [modeTag, RecoveryStorage3SUM.Variant.targetAns]
  rw [hf, ha]
  simp [QCtx.Z0, zOf, St.init]

/-! ## The program and its composition -/

/-- The eight phase codes. -/
structure Phs where
  hdr : HS
  brute : HS
  scan : HS
  maps : HS
  bk : HS
  fft : HS
  tgt : HS
  out : HS

def runLoopHS (P : Phs) : HS :=
  forLoop vJ vJJ vJcv vONE (.seq P.bk (.seq P.fft (forLoop vI vNC vIcv vONE2 P.tgt)))

def qrHS (P : Phs) : HS :=
  .seq P.hdr (.seq (.ite vVB P.brute (.ite vVF .skip (.seq P.scan (.seq P.maps (runLoopHS P)))))
    P.out)

/-- The phase specifications for one query, with constants `K`. -/
structure Specs (X : QCtx) (P : Phs) (K : QK) : Prop where
  hdr : ∀ E : Env, ZRuns E X.w P.hdr X.Z0 (K.kH * shHdr X) (Hdr X)
  brute : ∀ (E : Env) (Z : ZS), Hdr X Z → modeTag X.st = 0 →
    ZRuns E X.w P.brute Z (K.kB * shBrute X) (AnsRdy X)
  scan : ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
    ∀ Z : ZS, Hdr X Z → ZRuns E X.w P.scan Z (K.kS * shScan X) (Scanned X Rl runs dr)
  maps : ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
    ∀ Z : ZS, Scanned X Rl runs dr Z →
      ZRuns E X.w P.maps Z (K.kM * shMaps X) (RunInv X Rl runs dr 0)
  bk : ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
    ∀ j < X.JJ, ∀ Z : ZS, RunInv X Rl runs dr j Z → Z.v vJ = j → Z.v vONE = 1 →
      ZRuns E X.w P.bk Z (K.kBk * shBk X) (BkInv X Rl runs dr j)
  fft : ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
    ∀ j < X.JJ, ∀ Z : ZS, BkInv X Rl runs dr j Z →
      ZRuns E X.w P.fft Z (K.kF * shFft X) (CgInv X Rl runs dr j)
  tgt : ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
    ∀ j < X.JJ, ∀ i < X.cs.length, ∀ Z : ZS, TInv X Rl runs dr j i Z → Z.v vI = i →
      Z.v vONE2 = 1 → Z.v vNC = X.cs.length →
      ZRuns E X.w P.tgt Z (K.kT * shTgt X) (fun Z' => TInv X Rl runs dr j (i + 1) Z' ∧
        Z'.v vI = Z.v vI ∧ Z'.v vNC = Z.v vNC ∧ Z'.v vONE2 = Z.v vONE2)
  out : ∀ (E : Env) (Z : ZS), AnsRdy X Z → ZRuns E X.w P.out Z (K.kO * shOut X) (OutOK X)

theorem qr_runs (X : QCtx) (P : Phs) (K : QK) (hP : Specs X P K)
    (hJw : (X.JJ : ℤ) < 2 ^ (X.w - 1)) (hCw : (X.cs.length : ℤ) < 2 ^ (X.w - 1)) {E : Env} :
    ZRuns E X.w (qrHS P) X.Z0 (qrCost X K) (OutOK X) := by
  unfold qrHS qrCost
  refine ZRuns.seq (hP.hdr E) (fun Z1 h1 => ?_)
  have hVB := h1.2.2.2.2.2.2.2.1
  have hVF := h1.2.2.2.2.2.2.2.2.1
  refine ZRuns.seq (ZRuns.ite h1.2.2.2.2.2.2.2.2.2.1 (fun hB => ?_) (fun hB =>
    ZRuns.ite h1.2.2.2.2.2.2.2.2.2.2.1 (fun hF => ?_) (fun hF => ?_)))
    (fun Z2 h2 => hP.out E Z2 h2)
  · refine hP.brute E Z1 h1 ?_
    rcases modeTag_cases X.st with h | h | h <;> rw [h] at hVB <;> [exact h; omega; omega]
  · refine zskip (fail_rdy X Z1 h1 ?_)
    rcases modeTag_cases X.st with h | h | h <;> rw [h] at hVB hVF <;> [omega; exact h; omega]
  · rcases hS : X.st with _ | _ | ⟨Rl, runs, dr⟩
    · rw [hS] at hVB; simp [modeTag] at hVB; omega
    · rw [hS] at hVF; simp [modeTag] at hVF; omega
    unfold runLoopHS cOk
    refine ZRuns.seq (hP.scan E Rl runs dr hS Z1 h1) (fun Z2 h2 => ?_)
    refine ZRuns.seq (hP.maps E Rl runs dr hS Z2 h2) (fun Z3 h3 => ?_)
    have hloop := zfor (E := E) (w := X.w) vJ vJJ vJcv vONE (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (.seq P.bk (.seq P.fft (forLoop vI vNC vIcv vONE2 P.tgt)))
      X.JJ (cRun X K) hJw (RunInv X Rl runs dr)
      (fun k Z x u hx h => runInv_frame X Rl runs dr k Z x u hx h)
      (by
        intro j hj Z hI hvj hone hn
        refine ZRuns.seq (hP.bk E Rl runs dr hS j hj Z hI hvj hone) (fun Z5 h5 => ?_)
        refine ZRuns.seq (hP.fft E Rl runs dr hS j hj Z5 h5) (fun Z6 h6 => ?_)
        have hin := zfor (E := E) (w := X.w) vI vNC vIcv vONE2 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) P.tgt X.cs.length (K.kT * shTgt X) hCw
          (TInv X Rl runs dr j)
          (fun k Z x u hx h => tInv_frame X Rl runs dr j k Z x u hx h)
          (fun i hi Z hT hvi hone' hnc => hP.tgt E Rl runs dr hS j hj i hi Z hT hvi hone' hnc)
          Z6 (cg_tinv X Rl runs dr j Z6 h6) h6.1.2.2.2.2.2.1
        refine hin.mono le_rfl (fun Z7 h7 => ?_)
        obtain ⟨hr, hj7, hjj7, hone7⟩ := tinv_run X Rl runs dr j Z7 h7.1
        exact ⟨hr, by rw [hj7, hvj], by rw [hjj7, hn], by rw [hone7, hone]⟩)
      Z3 h3 h3.1.2.2.2.2.2.2.1
    exact hloop.mono le_rfl (fun Z4 h4 => runInv_final X Rl runs dr hS Z4 h4.1)

theorem coinFree_unbase (P : List OInstr) (h : OCoinFree P) : CoinFree (P.map unbase) := by
  intro i j hm
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
  cases x with
  | base I => simp only [unbase] at hxe; subst hxe; exact h i j hx
  | eval _ _ => simp [unbase] at hxe

theorem qrHS_free (P : Phs) (h1 : P.hdr.CoinFree ∧ P.hdr.EvalFree)
    (h2 : P.brute.CoinFree ∧ P.brute.EvalFree) (h3 : P.scan.CoinFree ∧ P.scan.EvalFree)
    (h4 : P.maps.CoinFree ∧ P.maps.EvalFree) (h5 : P.bk.CoinFree ∧ P.bk.EvalFree)
    (h6 : P.fft.CoinFree ∧ P.fft.EvalFree) (h7 : P.tgt.CoinFree ∧ P.tgt.EvalFree)
    (h8 : P.out.CoinFree ∧ P.out.EvalFree) : (qrHS P).CoinFree ∧ (qrHS P).EvalFree := by
  refine ⟨?_, ?_⟩ <;>
    simp only [qrHS, runLoopHS, forLoop, HS.CoinFree, HS.EvalFree, h1.1, h1.2, h2.1, h2.2, h3.1,
      h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, and_self]

end RS3_QRG

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR RS3_QRG in
theorem solution (cfg : RecoveryStorage3SUM.Variant.Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c)
    (hD : 1 ≤ cfg.D) (H κ q : ℕ) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ (e : ℕ) (C : ℝ) (Q : List Instr), 0 < C ∧ CoinFree Q ∧
      ∀ (n : ℕ) (as bs : List ℤ), LegalInput H κ n as bs →
      ∀ st, RecoveryStorage3SUM.Variant.WFStored cfg as bs st →
      ∀ mP : ℤ → BitVec (wordWidth b n),
        StoredAs (RecoveryStorage3SUM.Variant.storedWords cfg as bs st) mP →
      ∀ as' bs' cs : List ℤ, LegalQuery H κ q n as bs as' bs' cs → ∀ ω' : Coins, ∃ mQ,
        exec Q ω' (softSteps C (3 / 2 + (cfg.a : ℝ) / cfg.c) e n) 0 0
            (queryMemory (wordWidth b n) mP (queryInput as' bs' cs)) = some mQ ∧
          RecoveryStorage3SUM.Variant.AnswersAs mQ
            (RecoveryStorage3SUM.Variant.targetAns cfg as bs st as'.toFinset bs'.toFinset) cs := by
  obtain ⟨b₀Q, eQ, CQ, Qfn, hCQ, hQcf, hQ⟩ := RecoveryStorage3SUM.FN.fn_query cfg.D hD
  let G : GP := ⟨Qfn, b₀Q + bFit cfg.D + opBoundQ Qfn + Qfn.length, eQ, CQ, bFF H κ⟩
  have hG : G.Valid cfg.D := ⟨hCQ, hQcf, hQ (b₀Q + bFit cfg.D + opBoundQ Qfn + Qfn.length) (by omega)⟩
  refine ⟨b0 cfg G H κ q, fun b hb => ?_⟩
  let S : QSt := ⟨cfg, H, κ, q, b, G⟩
  have hS : S.OK := ⟨hc, hac, hD, hG, by simp only [S, G]; omega, by simp only [S, G]; omega,
    by simp only [S, G]; omega, le_rfl, hb⟩
  obtain ⟨p1, f1, g1, kH, s1⟩ := ph_hdr S hS
  obtain ⟨p2, f2, g2, kB, s2⟩ := ph_brute S hS
  obtain ⟨p3, f3, g3, kS, s3⟩ := ph_scan S hS
  obtain ⟨p4, f4, g4, kM, s4⟩ := ph_maps S hS
  obtain ⟨p5, f5, g5, kBk, s5⟩ := ph_bk S hS
  obtain ⟨p6, f6, g6, kF, s6⟩ := ph_fft S hS
  obtain ⟨p7, f7, g7, kT, s7⟩ := ph_tgt S hS
  obtain ⟨p8, f8, g8, kO, s8⟩ := ph_out S hS
  let P : Phs := ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩
  let K : QK := ⟨kH, kB, kS, kM, kBk, kF, kT, kO⟩
  obtain ⟨e, C, hC, hcost⟩ := cost_bound S hS K
  obtain ⟨hcf, hef⟩ := qrHS_free P ⟨f1, g1⟩ ⟨f2, g2⟩ ⟨f3, g3⟩ ⟨f4, g4⟩
    ⟨f5, g5⟩ ⟨f6, g6⟩ ⟨f7, g7⟩ ⟨f8, g8⟩
  refine ⟨e, C, (qrHS P).prog.map unbase, hC, coinFree_unbase _ (HS.prog_coinFree _ hcf), ?_⟩
  intro n as bs hleg st hwf mP hsto as' bs' cs hq ω'
  let X : QCtx := ⟨S, n, as, bs, as', bs', cs, st, mP, hleg, hwf, hsto, hq⟩
  have hXS : X.S = S := rfl
  let E : Env := ⟨0, fun _ => 0, ω'⟩
  have hspec : Specs X P K :=
    ⟨s1 X hXS, s2 X hXS, s3 X hXS, s4 X hXS, s5 X hXS, s6 X hXS, s7 X hXS, s8 X hXS⟩
  obtain ⟨hw2, hJw, hCw⟩ := width_ok S hS X hXS
  have hR := qr_runs X P K hspec hJw hCw (E := E)
  have hw : 0 < X.w := by omega
  have hemb : X.Z0.emb X.w = St.init X.m0 := zOf_emb _
  have hR0 := hR 0
  rw [hemb] at hR0
  obtain ⟨m', A', c', ⟨-, Z', rfl, hout⟩, hrep, hexe⟩ :=
    hR0.run_le hw X.m0 (Rep.queryMemory _ _ _)
  have hT := hcost X hXS
  refine ⟨m', ?_, ?_⟩
  · rw [HS.exec_prog _ hef E.N E.f]
    exact hexe _ hT
  · have hcell : ∀ k : ℕ, (Z'.e k = 0 ∨ Z'.e k = 1) → (m' (k : ℤ)).toNat = (Z'.e k).toNat := by
      intro k hk
      rw [hrep.2.2 k]
      show (iv X.w (Z'.e k)).toNat = _
      have h2 : (1 : ℤ) < 2 ^ X.w := by
        have : (2 : ℤ) ^ 1 ≤ 2 ^ X.w := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      rcases hk with hk | hk
      · rw [hk]; try simp [iv]
      · rw [hk]; exact toNat_iv (by norm_num) h2
    obtain ⟨ho0, hoi⟩ := hout
    refine ⟨?_, fun i c hic => ?_⟩
    · have := hcell 0 (by rw [ho0]; split_ifs <;> simp)
      simp only [Nat.cast_zero] at this
      rw [this, ho0]
      change Int.toNat (if X.cs.any X.ans = true then 1 else 0) =
        (if X.cs.any X.ans = true then 1 else 0)
      split_ifs <;> rfl
    · have hi : i < cs.length := (List.getElem?_eq_some_iff.mp hic).1
      have hc' : cs.getD i 0 = c := by rw [List.getD_eq_getElem?_getD, hic]; rfl
      have hoi' := hoi i hi
      rw [hc'] at hoi'
      have := hcell (i + 1) (by rw [hoi']; split_ifs <;> simp)
      push_cast at this
      rw [this, hoi']
      change Int.toNat (if X.ans c = true then 1 else 0) = (if X.ans c = true then 1 else 0)
      split_ifs <;> rfl
