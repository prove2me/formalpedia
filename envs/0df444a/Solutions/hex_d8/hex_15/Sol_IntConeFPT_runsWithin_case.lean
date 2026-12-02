-- Prove2me | solution 1 for IntConeFPT.runsWithin_case
-- status  : ACCEPTED   (prove)
-- author  : @ohnesorgefelix
-- created : 2026-12-01T12:20:55.178814+00:00
-- url     : https://prove2.me/submissions/f797e045-cb36-40ed-855d-4d56b8c24170

import Mathlib
import Definitions.hex_10.hex_1d.Def_OnlineCRS_Combine_Sym
import Definitions.hex_7d.hex_b2.Def_IntConeFPT_Machine
import Definitions.hex_79.hex_f4.Def_IntConeFPT_OracleMachine
import Definitions.hex_12.hex_ae.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimePrimitives
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Theorems.hex_75.hex_f8.Thm_IntConeFPT_oracle_loop
import Theorems.hex_88.hex_56.Thm_IntConeFPT_oracle_substitution
import Theorems.hex_6f.hex_d3.Thm_IntConeFPT_runsWithin_chain
section
set_option autoImplicit false
open Turing Turing.MultiTapeTM
open OnlineCRS.Combine
namespace IntConeFPT.L13CC
def pair (s : Sym) : List Bool := [decide (2 ≤ s.1), decide (s.1 % 2 = 1)]
def bits (w : List Sym) : List Bool := w.flatMap pair
@[simp] lemma bits_nil : bits [] = [] := rfl
@[simp] lemma bits_cons (s : Sym) (w : List Sym) : bits (s :: w) = pair s ++ bits w := rfl
@[simp] lemma bits_append (u v : List Sym) : bits (u ++ v) = bits u ++ bits v := by
  simp [bits, List.flatMap_append]
lemma bits_length (w : List Sym) : (bits w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [pair, ih]; omega
def rows (x : List Bool) : List (List Bool) := Cslib.BitString.listRows (x.length / 2) 2 x
theorem rows_pt : ComputableInPolyTime rows encBits (encList encBits) := by
  unfold rows
  fun_prop
lemma rows_bits (w : List Sym) : rows (bits w) = w.map pair := by
  unfold rows
  rw [bits_length, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [List.length_cons, bits_cons, Cslib.BitString.listRows_succ_append _ _ (by simp [pair]), ih]
    rfl
def frameB (a : List Bool) : List Bool := (rows a).flatMap fun r => [false, false] ++ r
theorem frameB_pt : ComputableInPolyTime frameB encBits encBits := by
  unfold frameB
  exact (ComputableTidilyInPolyTime.flatMapToBitsWithInput (list := fun a : List Bool => rows a)
    (f := fun _ r => [false, false] ++ r) rows_pt.tidy
    (by fun_prop : ComputableInPolyTime (fun p : List Bool × List Bool => [false, false] ++ p.2)
      (encPair encBits encBits) encBits).tidy).computableInPolyTime
lemma frameB_bits (w : List Sym) :
    frameB (bits w) = bits (w.flatMap fun s => [(0 : Sym), s]) := by
  unfold frameB
  rw [rows_bits, List.flatMap_map]
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp only [List.flatMap_cons, ih, bits_append]
    rfl
lemma bits_frame (w b : List Sym) :
    bits (w.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: b) =
      frameB (bits w) ++ ([false, true] ++ bits b) := by
  rw [frameB_bits, bits_append, bits_cons]
  rfl
lemma drop_pt (n : ℕ) : ComputableInPolyTime (fun X : List Bool => X.drop n) encBits encBits :=
  (ComputableTidilyInPolyTime.bitsDropWithInput (ComputableInPolyTime.id').tidy
    (ComputableInPolyTime.const n).tidy).computableInPolyTime
lemma app_pt {α : Type} {enc : α ↪ List Bool} {f g : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun x => f x ++ g x) enc encBits :=
  (ComputableTidilyInPolyTime.bitsAppend hf.tidy hg.tidy).computableInPolyTime
def stepA (X : List Bool) : List Bool :=
  if X.getD 1 false then
    (if X.getD 2 false && X.getD 3 false then [true, true] ++ X.drop 2
     else frameB (X.drop 2) ++ [false, true, false, false])
  else [true, true, false, false] ++ X.drop 6
def stepB (X : List Bool) : List Bool :=
  if X.getD 1 false then
    (if X.getD 2 false then frameB (X.drop 4) ++ [false, true, false, false]
     else [true, true] ++ X.drop 4)
  else [true, true] ++ X.drop 6
theorem stepA_pt : ComputableInPolyTime stepA (Function.Embedding.refl (List Bool))
    (Function.Embedding.refl (List Bool)) := by
  have : ComputableInPolyTime stepA encBits encBits := by
    unfold stepA
    refine ComputableInPolyTime.ite' (by fun_prop)
      (ComputableInPolyTime.ite' (by fun_prop)
        (app_pt (ComputableInPolyTime.const _) (drop_pt 2))
        (app_pt (frameB_pt.comp (drop_pt 2)) (ComputableInPolyTime.const _)))
      (app_pt (ComputableInPolyTime.const _) (drop_pt 6))
  exact this
theorem stepB_pt : ComputableInPolyTime stepB (Function.Embedding.refl (List Bool))
    (Function.Embedding.refl (List Bool)) := by
  have : ComputableInPolyTime stepB encBits encBits := by
    unfold stepB
    refine ComputableInPolyTime.ite' (by fun_prop)
      (ComputableInPolyTime.ite' (by fun_prop)
        (app_pt (frameB_pt.comp (drop_pt 4)) (ComputableInPolyTime.const _))
        (app_pt (ComputableInPolyTime.const _) (drop_pt 4)))
      (app_pt (ComputableInPolyTime.const _) (drop_pt 6))
  exact this
end IntConeFPT.L13CC
end
section
set_option autoImplicit false
open Turing Turing.MultiTapeTM
open OnlineCRS.Combine
namespace IntConeFPT.L13CC
def frame (x y : List Sym) : List Sym := x.flatMap (fun s => [(0 : Sym), s]) ++ 1 :: y
def LoopOK (step : List Bool → List Bool) (OM : OracleMachine) (cl : ℕ) : Prop :=
  ∀ (O : List Sym → List Sym) (G : List Sym → Prop) (inp out : List Sym) (R S : ℕ)
    (σ q st : ℕ → List Sym), σ 0 = 1 :: inp →
    (∀ i < R, step (bits (σ i)) = bits (frame (q i) (st i)) ∧ G (q i) ∧
      σ (i + 1) = frame (st i) (O (q i))) →
    step (bits (σ R)) = bits (3 :: out) → (∀ i ≤ R, (σ i).length ≤ S) →
    ORunsWithin OM O G inp out ((R + 1) * (S + 2) ^ cl)
lemma bits_frame' (w b : List Sym) : bits (frame w b) = frameB (bits w) ++ ([false, true] ++ bits b) :=
  bits_frame w b
lemma frame_zero (a : List Sym) : frame [0] a = 0 :: 0 :: 1 :: a := rfl
lemma stepA_ask (x : List Sym) (hx : x.head? ≠ some 3) :
    stepA (bits (1 :: x)) = bits (frame x [0]) := by
  rw [bits_frame']
  have h : ((bits (1 :: x)).getD 2 false && (bits (1 :: x)).getD 3 false) = false := by
    rcases x with _ | ⟨s, x⟩
    · rfl
    · have hs : s ≠ 3 := fun e => hx (by simp [e])
      fin_cases s <;> simp_all [pair]
  unfold stepA
  rw [h]
  rfl
lemma stepA_pass (x : List Sym) : stepA (bits (1 :: 3 :: x)) = bits (3 :: 3 :: x) := rfl
lemma stepA_res (a : List Sym) : stepA (bits (frame [0] a)) = bits (3 :: 0 :: a) := rfl
lemma stepB_pass (a : List Sym) : stepB (bits (1 :: 0 :: a)) = bits (3 :: a) := rfl
lemma stepB_ask (x : List Sym) : stepB (bits (1 :: 3 :: x)) = bits (frame x [0]) := by
  rw [bits_frame']
  rfl
lemma stepB_res (a : List Sym) : stepB (bits (frame [0] a)) = bits (3 :: a) := rfl
lemma rw_mono {M : Machine} {i o : List Sym} {T T' : ℝ} (h : RunsWithin M i o T) (hT : T ≤ T') :
    RunsWithin M i o T' := by
  obtain ⟨m, hm, h⟩ := h
  exact ⟨m, hm.trans hT, h⟩
lemma term_le (c r S : ℕ) (hr : r ≤ 1) (N U X : ℝ) (hN : 2 ≤ N) (_hU : 1 ≤ U)
    (hS : (S : ℝ) + 2 ≤ 3 * N) (hX0 : 0 ≤ X) (hX : X ≤ 2 * N * U) :
    4 * ((((r + 1) * (S + 2) ^ c : ℕ) : ℝ) + 1) * X ≤ 24 * 3 ^ c * N ^ (c + 1) * U := by
  have hr' : ((r : ℝ) + 1) ≤ 2 := by
    have : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    linarith
  have hp : ((S : ℝ) + 2) ^ c ≤ (3 * N) ^ c := pow_le_pow_left₀ (by positivity) hS c
  have h1 : (((r + 1) * (S + 2) ^ c : ℕ) : ℝ) ≤ 2 * (3 * N) ^ c := by
    push_cast
    exact mul_le_mul hr' hp (by positivity) (by norm_num)
  have h2 : (1 : ℝ) ≤ (3 * N) ^ c := one_le_pow₀ (by linarith)
  have h3 : (((r + 1) * (S + 2) ^ c : ℕ) : ℝ) + 1 ≤ 3 * (3 * N) ^ c := by linarith
  calc 4 * ((((r + 1) * (S + 2) ^ c : ℕ) : ℝ) + 1) * X
      ≤ 4 * (3 * (3 * N) ^ c) * (2 * N * U) := by
        apply mul_le_mul (by linarith) hX hX0 (by positivity)
    _ = 24 * 3 ^ c * N ^ (c + 1) * U := by rw [mul_pow, pow_succ]; ring
lemma final_arith (cA cB : ℕ) (N U t1 t2 e : ℝ) (hN : 2 ≤ N) (hU : 1 ≤ U)
    (h1 : t1 ≤ 24 * 3 ^ cA * N ^ (cA + 1) * U) (h2 : t2 ≤ 24 * 3 ^ cB * N ^ (cB + 1) * U)
    (he : e ≤ 2 * N) :
    t1 + t2 + e ≤ ((24 * 3 ^ cA + 24 * 3 ^ cB + 3 + cA + cB + 1 : ℕ) : ℝ) * U *
      N ^ (24 * 3 ^ cA + 24 * 3 ^ cB + 3 + cA + cB + 1) := by
  set c := 24 * 3 ^ cA + 24 * 3 ^ cB + 3 + cA + cB + 1 with hc
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have pA : N ^ (cA + 1) ≤ N ^ c := pow_le_pow_right₀ hN1 (by omega)
  have pB : N ^ (cB + 1) ≤ N ^ c := pow_le_pow_right₀ hN1 (by omega)
  have p1 : N ≤ N ^ c := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ c := pow_le_pow_right₀ hN1 (by omega)
  have hP0 : 0 ≤ N ^ c := by positivity
  have hcast : (24 * 3 ^ cA + 24 * 3 ^ cB + 3 : ℝ) ≤ (c : ℝ) := by
    rw [hc]; push_cast; linarith [(Nat.cast_nonneg cA : (0 : ℝ) ≤ cA), (Nat.cast_nonneg cB : (0 : ℝ) ≤ cB)]
  have e1 : 24 * 3 ^ cA * N ^ (cA + 1) * U ≤ 24 * 3 ^ cA * N ^ c * U := by gcongr
  have e2 : 24 * 3 ^ cB * N ^ (cB + 1) * U ≤ 24 * 3 ^ cB * N ^ c * U := by gcongr
  have e3 : e ≤ 3 * N ^ c * U := by nlinarith
  have e4 : (24 * 3 ^ cA + 24 * 3 ^ cB + 3 : ℝ) * U * N ^ c ≤ (c : ℝ) * U * N ^ c := by gcongr
  nlinarith
theorem runsWithin_case (A B : Machine) :
    ∃ (c : ℕ) (W : Machine), ∀ (x y : List Sym) (T : ℝ), 0 ≤ T →
      (x.head? ≠ some 3 → RunsWithin A x y T →
        RunsWithin W x y (c * (T + 1) * ((x.length : ℝ) + y.length + 2) ^ c)) ∧
      (RunsWithin B x y T →
        RunsWithin W (3 :: x) y (c * (T + 1) * ((x.length : ℝ) + y.length + 2) ^ c)) := by
  obtain ⟨cA, OMA, hA⟩ := IntConeFPT.oracle_loop stepA stepA_pt
  have hLA : LoopOK stepA OMA cA := hA
  obtain ⟨cB, OMB, hB⟩ := IntConeFPT.oracle_loop stepB stepB_pt
  have hLB : LoopOK stepB OMB cB := hB
  obtain ⟨W1, hW1⟩ := IntConeFPT.oracle_substitution OMA A
  obtain ⟨W2, hW2⟩ := IntConeFPT.oracle_substitution OMB B
  obtain ⟨W, hW⟩ := IntConeFPT.runsWithin_chain W1 W2
  clear hA hB
  refine ⟨24 * 3 ^ cA + 24 * 3 ^ cB + 3 + cA + cB + 1, W, fun x y T hT => ⟨fun hx hAr => ?_, fun hBr => ?_⟩⟩
  all_goals
    set N : ℝ := (x.length : ℝ) + y.length + 2 with hNdef
    have hN : 2 ≤ N := by
      have : (0 : ℝ) ≤ x.length + y.length := by positivity
      linarith
    have hU : (1 : ℝ) ≤ T + 1 := by linarith
    have hxN : (x.length : ℝ) ≤ N := by have : (0 : ℝ) ≤ y.length := by positivity
                                        linarith
    have hyN : (y.length : ℝ) ≤ N := by have : (0 : ℝ) ≤ x.length := by positivity
                                        linarith
  ·
    have r1 := hLA (fun _ => y) (fun q => q = x) x (0 :: y) 1 (x.length + y.length + 3)
      (fun i => if i = 0 then 1 :: x else frame [0] y) (fun _ => x) (fun _ => [0]) rfl
      (fun i hi => by
        have : i = 0 := by omega
        subst this
        exact ⟨stepA_ask x hx, rfl, rfl⟩)
      (stepA_res y)
      (fun i hi => by
        by_cases h0 : i = 0
        · subst h0; simp; omega
        · simp [h0, frame_zero])
    have s1 := hW1 (fun _ => y) (fun q => q = x) x (0 :: y) _ x.length y.length T hT r1
      (fun q hq => by subst hq; exact ⟨le_rfl, le_rfl, hAr⟩)
    have r2 := hLB (fun _ => []) (fun _ => False) (0 :: y) y 0 (y.length + 2)
      (fun _ => 1 :: 0 :: y) (fun _ => []) (fun _ => []) rfl (fun i hi => absurd hi (by omega))
      (stepB_pass y) (fun i _ => by simp)
    have s2 := hW2 (fun _ => []) (fun _ => False) (0 :: y) y _ 0 0 0 le_rfl r2 (fun q hq => hq.elim)
    refine rw_mono (hW _ _ _ _ _ s1 s2) ?_
    have t1 := term_le cA 1 (x.length + y.length + 3) le_rfl N (T + 1) (T + x.length + y.length + 4)
      hN hU (by push_cast; linarith) (by positivity) (by nlinarith)
    have t2 := term_le cB 0 (y.length + 2) (by norm_num) N (T + 1) (0 + ((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 4)
      hN hU (by push_cast; linarith) (by norm_num) (by push_cast; nlinarith)
    have := final_arith cA cB N (T + 1) _ _ (2 * (((0 :: y).length : ℕ) + 1 : ℝ)) hN hU t1 t2
      (by simp only [List.length_cons]; push_cast; linarith)
    push_cast at this ⊢
    linarith
  ·
    have r1 := hLA (fun _ => []) (fun _ => False) (3 :: x) (3 :: x) 0 (x.length + 2)
      (fun _ => 1 :: 3 :: x) (fun _ => []) (fun _ => []) rfl (fun i hi => absurd hi (by omega))
      (stepA_pass x) (fun i _ => by simp)
    have s1 := hW1 (fun _ => []) (fun _ => False) (3 :: x) (3 :: x) _ 0 0 0 le_rfl r1
      (fun q hq => hq.elim)
    have r2 := hLB (fun _ => y) (fun q => q = x) (3 :: x) y 1 (x.length + y.length + 3)
      (fun i => if i = 0 then 1 :: 3 :: x else frame [0] y) (fun _ => x) (fun _ => [0]) rfl
      (fun i hi => by
        have : i = 0 := by omega
        subst this
        exact ⟨stepB_ask x, rfl, rfl⟩)
      (stepB_res y)
      (fun i hi => by
        by_cases h0 : i = 0
        · subst h0; simp; omega
        · simp [h0, frame_zero])
    have s2 := hW2 (fun _ => y) (fun q => q = x) (3 :: x) y _ x.length y.length T hT r2
      (fun q hq => by subst hq; exact ⟨le_rfl, le_rfl, hBr⟩)
    refine rw_mono (hW _ _ _ _ _ s1 s2) ?_
    have t1 := term_le cA 0 (x.length + 2) (by norm_num) N (T + 1) (0 + ((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 4)
      hN hU (by push_cast; linarith) (by norm_num) (by push_cast; nlinarith)
    have t2 := term_le cB 1 (x.length + y.length + 3) le_rfl N (T + 1) (T + x.length + y.length + 4)
      hN hU (by push_cast; linarith) (by positivity) (by nlinarith)
    have := final_arith cA cB N (T + 1) _ _ (2 * (((3 :: x).length : ℕ) + 1 : ℝ)) hN hU t1 t2
      (by simp only [List.length_cons]; push_cast; linarith)
    push_cast at this ⊢
    linarith
end IntConeFPT.L13CC
end
open OnlineCRS.Combine IntConeFPT in
theorem solution (A B : Machine) :
    ∃ (c : ℕ) (W : Machine), ∀ (x y : List Sym) (T : ℝ), 0 ≤ T →
      (x.head? ≠ some 3 → RunsWithin A x y T →
        RunsWithin W x y (c * (T + 1) * ((x.length : ℝ) + y.length + 2) ^ c)) ∧
      (RunsWithin B x y T →
        RunsWithin W (3 :: x) y (c * (T + 1) * ((x.length : ℝ) + y.length + 2) ^ c)) :=
  IntConeFPT.L13CC.runsWithin_case A B
