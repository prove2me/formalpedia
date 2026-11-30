-- Prove2me | solution 1 for ExplicitTensorBarrier694.Explicit.explicitFamily_polynomialTimeExplicit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:46:23.115376+00:00
-- url     : https://prove2.me/submissions/784755a9-9931-40e4-ba38-f9575b039ae3

import Mathlib
import Definitions.hex_60.hex_cc.Def_ExplicitTensorBarrier694_Explicit_Explicitness
import Definitions.hex_23.hex_d0.Def_OAIQWRHT004

-- ===== from Solutions/Expl_Interface.lean

/-! Shared interface for the explicitness proof (forks EXA, EXB, EXC).
Do not edit without the coordinator. -/

namespace ExplIface

open ExplicitTensorBarrier694.Explicit

/-- 3-bit code of a tape symbol: the bits of `s.val`, least significant first. -/
def symBits (s : Symbol) : List Bool := [s.val.testBit 0, s.val.testBit 1, s.val.testBit 2]

/-- Bit encoding of a word of symbols, three bits per symbol. -/
def wordBits (w : List Symbol) : List Bool := w.flatMap symBits

/-- The bit string the compiled stack machine must produce for input `n`. -/
def outBits (n : ℕ) : List Bool := wordBits (tensorWord (explicitFamily n))

/-- The literal 1/2 digit embedding of bits into the 4-letter alphabet (OAI's raw adapter). -/
def raw4 (b : Bool) : Fin 4 := if b then 2 else 1

/-- `binary n` over the 4-letter alphabet (same digits 1 = zero, 2 = one). -/
def binary4 (n : ℕ) : List (Fin 4) :=
  (if n = 0 then [0] else (Nat.digits 2 n).reverse).map (fun b => if b = 0 then 1 else 2)

/-- EXA's deliverable: the output bit string is polynomial-time (in unary `n`)
in OAI's compositional stack-program framework. -/
def WordPoly : Prop :=
  OAI.RationalHitting.StackLanguage.Poly
    (fun n : OAI.RationalHitting.StackLanguage.Unary =>
      (⟨outBits n.val⟩ : OAI.RationalHitting.StackLanguage.BitWord))

/-- EXB's deliverable: a finite-state TM0 machine over `Fin 4` which, on `binary4 n`,
halts in polynomially many steps with the output bits (as 1/2 digits) exactly on the tape. -/
def Fin4Machine : Prop :=
  ∃ (m : ℕ) (G : Turing.TM0.Machine (Fin 4) (Fin (m + 1))) (C d : ℕ),
    ∀ n : ℕ, 0 < n → ∃ u ≤ C * (n + 1) ^ d, ∃ a,
      OAI.RationalHitting.TMTime.exec (Turing.TM0.step G) u (Turing.TM0.init (binary4 n)) = some a ∧
      Turing.TM0.step G a = none ∧
      a.Tape = Turing.Tape.mk₁ ((outBits n).map raw4)

end ExplIface

-- ===== from Solutions/Sol_EXB_compiler.lean

section
-- module Solutions.OAIQW_RationalHitting.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. -/
section OAICompat434
theorem dite_eq_left {α : Sort _} {p : Prop} {_ : Decidable p} {a : p → α} {b : ¬p → α} (h : p) :
    (if hp : p then a hp else b hp) = a h := dif_pos h
theorem dite_eq_right {α : Sort _} {p : Prop} {_ : Decidable p} {a : p → α} {b : ¬p → α} (h : ¬p) :
    (if hp : p then a hp else b hp) = b h := dif_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQW_RationalHitting.StackLanguage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.TMTime
open Turing

lemma exec_add {α : Type*} (step : α → Option α) (s t : ℕ) (a : α) :
    exec step (s+t) a = (exec step s a).bind (exec step t) := by
  induction s generalizing a with
  | zero => simp [exec]
  | succ s ih =>
    simp only [Nat.succ_add,exec,ih,Option.bind_assoc]

lemma exec_trans {α : Type*} {step : α → Option α} {s t : ℕ} {a b c : α}
    (h : exec step s a = some b) (h' : exec step t b = some c) :
    exec step (s+t) a = some c := by rw [exec_add,h,Option.bind_some,h']

lemma exec_positive_congr {α : Type*} {step : α → Option α} {t : ℕ} (ht : 0<t)
    {a b : α} (h : step a = step b) : exec step t a = exec step t b := by
  cases t with
  | zero => omega
  | succ t => simp only [exec,h]

namespace OneToZero
variable {Γ Λ σ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]

/-- Each TM1 macro-step takes at most its statement size in real TM0 steps.
Load and branch are absorbed into the next primitive step by Mathlib's compiler. -/
theorem statement_time (M : Λ → TM1.Stmt Γ Λ σ) (q : TM1.Stmt Γ Λ σ) (v : σ) (T : Tape Γ) :
    ∃ t, 0<t ∧ t ≤ weight q ∧
      exec (TM0.step (TM1to0.tr M)) t ⟨(some q,v),T⟩ =
        some (TM1to0.trCfg M (TM1.stepAux q v T)) := by
  induction q generalizing v T with
  | move d q ih =>
    obtain ⟨t,ht,hb,he⟩ := ih v (T.move d)
    refine ⟨t+1,by omega,by simpa [weight] using Nat.add_le_add_right hb 1,?_⟩
    simpa only [exec,TM0.step,TM1to0.tr,TM1to0.trAux,
      Option.map_some,Option.bind_some,TM1.stepAux] using he
  | write f q ih =>
    obtain ⟨t,ht,hb,he⟩ := ih v (T.write (f T.head v))
    refine ⟨t+1,by omega,by simpa [weight] using Nat.add_le_add_right hb 1,?_⟩
    simpa only [exec,TM0.step,TM1to0.tr,TM1to0.trAux,
      Option.map_some,Option.bind_some,TM1.stepAux] using he
  | load f q ih =>
    obtain ⟨t,ht,hb,he⟩ := ih (f T.head v) T
    refine ⟨t,ht,by simp only [weight]; omega,?_⟩
    rw [exec_positive_congr ht (by rfl : TM0.step (TM1to0.tr M)
      ⟨(some (.load f q),v),T⟩ = TM0.step (TM1to0.tr M) ⟨(some q,f T.head v),T⟩)]
    exact he
  | branch f q r ihq ihr =>
    cases hh : f T.head v with
    | false =>
      obtain ⟨t,ht,hb,he⟩ := ihr v T
      refine ⟨t,ht,by simp only [weight]; omega,?_⟩
      rw [exec_positive_congr ht (by simp only [TM0.step,TM1to0.tr,TM1to0.trAux,hh,Bool.cond_false] :
        TM0.step (TM1to0.tr M) ⟨(some (.branch f q r),v),T⟩ =
        TM0.step (TM1to0.tr M) ⟨(some r,v),T⟩)]
      simpa [TM1.stepAux,hh] using he
    | true =>
      obtain ⟨t,ht,hb,he⟩ := ihq v T
      refine ⟨t,ht,by simp only [weight]; omega,?_⟩
      rw [exec_positive_congr ht (by simp only [TM0.step,TM1to0.tr,TM1to0.trAux,hh,Bool.cond_true] :
        TM0.step (TM1to0.tr M) ⟨(some (.branch f q r),v),T⟩ =
        TM0.step (TM1to0.tr M) ⟨(some q,v),T⟩)]
      simpa [TM1.stepAux,hh] using he
  | goto f =>
    refine ⟨1,by omega,by simp [weight],?_⟩
    simp [exec,TM0.step,TM1to0.tr,TM1to0.trAux,TM1.stepAux,TM1to0.trCfg,Tape.write_self]
  | halt =>
    refine ⟨1,by omega,by simp [weight],?_⟩
    simp [exec,TM0.step,TM1to0.tr,TM1to0.trAux,TM1.stepAux,TM1to0.trCfg,Tape.write_self]

/-- Linear transition overhead for a finitely supported TM1 program. -/
theorem execution_time (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ)
    (hs : TM1.Supports M S) (C : ℕ) (hC : ∀ l ∈ S, weight (M l) ≤ C)
    (t : ℕ) (a b : TM1.Cfg Γ Λ σ) (ha : a.l ∈ Finset.insertNone S)
    (hr : exec (TM1.step M) t a = some b) :
    ∃ u ≤ C*t, exec (TM0.step (TM1to0.tr M)) u (TM1to0.trCfg M a) =
      some (TM1to0.trCfg M b) := by
  induction t generalizing a with
  | zero =>
    simp only [exec,Option.some.injEq] at hr
    subst b
    exact ⟨0, by omega, rfl⟩
  | succ t ih =>
    obtain ⟨l,v,T⟩ := a
    cases l with
    | none => simp [exec,TM1.step] at hr
    | some l =>
      have hl : l ∈ S := Finset.some_mem_insertNone.mp ha
      have hnext : (TM1.stepAux (M l) v T).l ∈ Finset.insertNone S :=
        TM1.step_supports M hs (by rfl) ha
      change exec (TM1.step M) t (TM1.stepAux (M l) v T) = some b at hr
      obtain ⟨u,hu,he⟩ := ih _ hnext hr
      obtain ⟨v',_,hv',hv⟩ := statement_time M (M l) v T
      refine ⟨v'+u,?_,exec_trans hv he⟩
      have := hC l hl
      linarith

end OneToZero
end RationalHitting.TMTime

/-! A finite structured binary-stack language. Every primitive is a push,
pop, or transfer. -/
namespace RationalHitting.StackLanguage
open Turing
open RationalHitting.TMTime
variable {K : Type} [DecidableEq K]

/-- Exact big-step correctness in real TM2 steps, with no unbounded internal
state or alphabet. -/
theorem eval_compiles {p : Program K} {s v : Store K} {t : ℕ}
    (h : Eval p s v t) (main : Program K) (ps : List (Program K)) :
    exec (TM2.step (machine main)) t (cfg (p::ps) s) = some (cfg ps v) := by
  induction h generalizing ps with
  | skip s => rfl
  | push k b s => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump]
  | drop k s => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump]
  | transfer a b s =>
    cases hh : s a with
    | nil => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,transfer,hh]
    | cons x xs => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,transfer,hh]
  | @seq p q s u v t w hp hq ihp ihq =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.seq p q::ps) s) =
        some (cfg (p::q::ps) s) := by rfl
    simpa only [Nat.add_assoc] using exec_trans h₁ (exec_trans (ihp (q::ps)) (ihq ps))
  | @branchNone k p q r s v t hh h ih =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.branch k p q r::ps) s) =
        some (cfg (p::ps) s) := by simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
    exact exec_trans h₁ (ih ps)
  | @branchFalse k p q r s v t ls hh h ih =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.branch k p q r::ps) s) =
        some (cfg (q::ps) s) := by simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
    exact exec_trans h₁ (ih ps)
  | @branchTrue k p q r s v t ls hh h ih =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.branch k p q r::ps) s) =
        some (cfg (r::ps) s) := by simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
    exact exec_trans h₁ (ih ps)
  | @whileNil k p s hh =>
    simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
  | @whileCons k p s u v t w hh hp hw ihp ihw =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.loop k p::ps) s) =
        some (cfg (p::.loop k p::ps) s) := by
      cases hv : s k with
      | nil => exact (hh hv).elim
      | cons x xs => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hv]
    simpa only [Nat.add_assoc] using exec_trans h₁ (exec_trans (ihp (.loop k p::ps)) (ihw ps))

lemma root_closed (p : Program K) (ps : List (Program K)) (S : Finset (List (Program K)))
    (hs : locations p ps ⊆ S) : successors (p::ps) ⊆ S := by
  cases p with
  | skip | push k b | drop k | transfer a b => simpa [successors] using hs (exit_mem _ _)
  | seq a b => simpa [successors] using hs (by simp [locations])
  | branch k a b c =>
    simp only [successors,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hs (by simp [locations]),hs (by simp [locations]),hs (by simp [locations])⟩
  | loop k a =>
    simp only [successors,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hs (by simp [locations]),hs (by simp [locations])⟩

lemma locations_closed (p : Program K) (ps : List (Program K)) (S : Finset (List (Program K)))
    (hs : locations p ps ⊆ S) (hk : successors ps ⊆ S) :
    ∀ l ∈ locations p ps, successors l ⊆ S := by
  induction p generalizing ps S with
  | skip | push k b | drop k | transfer a b =>
    intro l hl
    simp only [locations,Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact root_closed _ _ _ hs
    · exact hk
  | seq a b iha ihb =>
    have hb : locations b ps ⊆ S := fun l hl => hs (by simp [locations,hl])
    have ha : locations a (b::ps) ⊆ S := fun l hl => hs (by simp [locations,hl])
    have hb' := ihb ps S hb hk
    intro l hl
    simp only [locations,Finset.mem_insert,Finset.mem_union] at hl
    rcases hl with rfl|hl|hl
    · exact root_closed _ _ _ hs
    · exact iha (b::ps) S ha (hb' _ (entry_mem b ps)) l hl
    · exact hb' l hl
  | branch k a b c iha ihb ihc =>
    intro l hl
    simp only [locations,Finset.mem_insert,Finset.mem_union] at hl
    rcases hl with rfl|(hl|hl)|hl
    · exact root_closed _ _ _ hs
    · exact iha ps S (fun x hx => hs (by simp [locations,hx])) hk l hl
    · exact ihb ps S (fun x hx => hs (by simp [locations,hx])) hk l hl
    · exact ihc ps S (fun x hx => hs (by simp [locations,hx])) hk l hl
  | loop k a ih =>
    intro l hl
    simp only [locations,Finset.mem_insert] at hl
    rcases hl with rfl|rfl|hl
    · exact root_closed _ _ _ hs
    · exact hk
    · exact ih _ S (fun x hx => hs (by simp [locations,hx])) (root_closed _ _ _ hs) l hl


lemma instruction_supported (S : Finset (Labels K)) (ps : List (Program K))
    (h : ∀ q ∈ successors ps, some q ∈ S) : TM2.SupportsStmt S (instruction ps) := by
  cases ps with
  | nil => trivial
  | cons p ps =>
    cases p <;> simp only [instruction,TM2.SupportsStmt,jump,successors,
      Finset.mem_insert,Finset.mem_singleton] at * <;> aesop

theorem machine_supported (p : Program K) : TM2.Supports (machine p) (support p) := by
  constructor
  · exact Finset.mem_insert_self _ _
  · intro q hq
    simp only [support,Finset.mem_insert,Finset.mem_image] at hq
    rcases hq with rfl|⟨ps,hps,rfl⟩
    · simp only [machine,jump,TM2.SupportsStmt]
      intro v
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨[p],entry_mem p [],rfl⟩)
    · apply instruction_supported
      intro qs hqs
      have hh := locations_closed p [] (locations p []) (fun _ h => h)
        (by simp [successors]) ps hps hqs
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨qs,hh,rfl⟩)

/-- Entry and halting are one actual macrostep apiece. -/
theorem complete_run {p : Program K} {s v : Store K} {t : ℕ} (h : Eval p s v t) :
    exec (TM2.step (machine p)) (t+2) ⟨some none,none,s⟩ = some ⟨none,none,v⟩ := by
  have he : exec (TM2.step (machine p)) 1 ⟨some none,none,s⟩ = some (cfg [p] s) := rfl
  have hf : exec (TM2.step (machine p)) 1 (cfg [] v) = some ⟨none,none,v⟩ := rfl
  simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
    exec_trans he (exec_trans (eval_compiles h p []) hf)

end RationalHitting.StackLanguage

end OAI
end

section
-- module Solutions.OAIQW_RationalHitting.StackSimulation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.TMTime.StackToOne
open Turing Turing.TM2to1
open TM2to1.Λ'
open Function
variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
variable [DecidableEq K] (M : Λ → TM2.Stmt Γ Λ σ)

lemma go_time {k} (o q v) {S : List (Γ k)} {L : ListBlank (∀ k, Option (Γ k))}
    (hL : L.map (proj k) = ListBlank.mk (S.map some).reverse) (n) (H : n ≤ S.length) :
    exec (TM1.step (tr M)) n ⟨some (go k o q), v, Tape.mk' ∅ (addBottom L)⟩ =
      some ⟨some (go k o q),v,(Tape.move Dir.right)^[n] (Tape.mk' ∅ (addBottom L))⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply exec_trans (ih (by omega))
    simp only [exec,TM1.step,Option.bind_some,TM1.stepAux,tr,
      Tape.mk'_nth_nat,Tape.move_right_n_head,addBottom_nth_snd]
    rw [stk_nth_val _ hL,List.getElem?_eq_getElem (by simpa using H)]
    simp only [Option.isNone_some,Bool.cond_false]
    rw [iterate_succ_apply']

lemma return_time {q v} {L : ListBlank (∀ k, Option (Γ k))} (n : ℕ) :
    exec (TM1.step (tr M)) n
      ⟨some (ret q), v, (Tape.move Dir.right)^[n] (Tape.mk' ∅ (addBottom L))⟩ =
      some ⟨some (ret q),v,Tape.mk' ∅ (addBottom L)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : TM1.step (tr M)
        ⟨some (ret q),v,(Tape.move Dir.right)^[n+1] (Tape.mk' ∅ (addBottom L))⟩ =
        some ⟨some (ret q),v,(Tape.move Dir.right)^[n] (Tape.mk' ∅ (addBottom L))⟩ := by
      simp only [TM1.step]
      congr 1
      rw [tr,TM1.stepAux,Tape.move_right_n_head,Tape.mk'_nth_nat,
        addBottom_nth_succ_fst,TM1.stepAux,iterate_succ',Function.comp_apply,Tape.move_right_left]
      rfl
    rw [exec,hstep,Option.bind_some]
    exact ih

lemma stackWeight_run.{v_1, v_2, v_3, v_4} {K : Type v_1}
  {Γ : K → Type v_2} {Λ : Type v_3} {σ : Type v_4} [DecidableEq K] {k : K}
  (o : Turing.TM2to1.StAct K Γ σ k) (q : Turing.TM2.Stmt Γ Λ σ) :
  RationalHitting.TMTime.StackToOne.stackWeight (Turing.TM2to1.stRun o q) =
    RationalHitting.TMTime.StackToOne.stackWeight q + 1 := by cases o <;> rfl

lemma stWrite_length.{v_1, v_2, v_4} {K : Type v_1} {Γ : K → Type v_2}
  {σ : Type v_4} [DecidableEq K] {k : K} (o : Turing.TM2to1.StAct K Γ σ k) (v : σ)
  (l : List (Γ k)) : (Turing.TM2to1.stWrite v l o).length ≤ l.length + 1 := by
  cases o <;> simp [stWrite,List.length_tail] ; omega

lemma updated_length {k : K} (o : StAct K Γ σ k) (v : σ)
    (S : ∀ k, List (Γ k)) (L : ℕ) (hS : ∀ k, (S k).length ≤ L) :
    ∀ j, (update S k (stWrite v (S k) o) j).length ≤ L+1 := by
  intro j
  by_cases h : j = k
  · subst j
    rw [Function.update_self]
    exact (stWrite_length o v (S k)).trans (Nat.add_le_add_right (hS k) 1)
  · rw [Function.update_of_ne h]
    exact (hS j).trans (by omega)

/-- Real TM1 transition count for the compiled continuation of a TM2 statement.
The multipliers count sweeps to and from actual stack tops. -/
theorem continuation_time (q : TM2.Stmt Γ Λ σ) (v : σ)
    (S : ∀ k, List (Γ k)) (T : ListBlank (∀ k, Option (Γ k))) (L : ℕ)
    (hT : ∀ k, T.map (proj k) = ListBlank.mk ((S k).map some).reverse)
    (hS : ∀ k, (S k).length ≤ L) :
    ∃ u b, u ≤ stackWeight q*(2*(L+stackWeight q)+3) ∧
      TrCfg (TM2.stepAux q v S) b ∧
      exec (TM1.step (tr M)) u (TM1.stepAux (trNormal q) v (Tape.mk' ∅ (addBottom T))) = some b := by
  induction q using stmtStRec generalizing v S T L with
  | run k o q ih =>
    have hg := go_time M o q v (hT k) (S k).length le_rfl
    obtain ⟨T',hT',hact⟩ := tr_respects_aux₂ (Λ := Λ) hT o
    have hactStep : exec (TM1.step (tr M)) 1
        ⟨some (go k o q),v,(Tape.move Dir.right)^[(S k).length] (Tape.mk' ∅ (addBottom T))⟩ =
        some ⟨some (ret q),stVar v (S k) o,
          (Tape.move Dir.right)^[(stWrite v (S k) o).length] (Tape.mk' ∅ (addBottom T'))⟩ := by
      simp only [exec,TM1.step,Option.bind_some,tr,TM1.stepAux,
        Tape.move_right_n_head,Tape.mk'_nth_nat,addBottom_nth_snd,
        stk_nth_val _ (hT k),List.getElem?_eq_none (le_of_eq List.length_reverse),
        Option.isNone_none,Bool.cond_true]
      rw [hact]
      simp only [TM1.stepAux,Function.update_self]
    have hr := return_time M (q := q) (v := stVar v (S k) o) (L := T') (stWrite v (S k) o).length
    obtain ⟨u,b,hu,hb,he⟩ := ih _ _ _ (L+1) hT' (updated_length o v S L hS)
    refine ⟨(S k).length+1+(stWrite v (S k) o).length+1+u,b,?_,?_,?_⟩
    · rw [stackWeight_run]
      have hl := hS k
      have hs := stWrite_length o v (S k)
      linarith
    · simpa only [step_run] using hb
    · simp only [trNormal_run,TM1.stepAux]
      rw [show (S k).length+1+(stWrite v (S k) o).length+1+u =
        (S k).length+1+(stWrite v (S k) o).length+(1+u) by omega]
      apply exec_trans (exec_trans (exec_trans hg hactStep) hr)
      change exec (TM1.step (tr M)) (1+u) _ = some b
      rw [exec_add]
      simpa only [exec,TM1.step,Option.bind_some,exec_zero,tr,TM1.stepAux,
        Tape.mk'_head,addBottom_head_fst,Bool.cond_true] using he
  | load f q ih => simpa only [TM2.stepAux,trNormal,TM1.stepAux,stackWeight] using ih (f v) S T L hT hS
  | branch f q r iq ir =>
    cases hh : f v with
    | false =>
      obtain ⟨u,b,hu,hb,he⟩ := ir v S T L hT hS
      refine ⟨u,b,?_,?_,?_⟩
      · simp only [stackWeight]
        apply hu.trans
        exact Nat.mul_le_mul (Nat.le_max_right _ _) (by omega)
      · simpa [TM2.stepAux,hh] using hb
      · simpa [trNormal,TM1.stepAux,hh] using he
    | true =>
      obtain ⟨u,b,hu,hb,he⟩ := iq v S T L hT hS
      refine ⟨u,b,?_,?_,?_⟩
      · simp only [stackWeight]
        apply hu.trans
        exact Nat.mul_le_mul (Nat.le_max_left _ _) (by omega)
      · simpa [TM2.stepAux,hh] using hb
      · simpa [trNormal,TM1.stepAux,hh] using he
  | goto f => exact ⟨0,_,by simp [stackWeight],TrCfg.mk T hT,rfl⟩
  | halt => exact ⟨0,_,by simp [stackWeight],TrCfg.mk T hT,rfl⟩

lemma statement_length (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k))
    (L : ℕ) (hS : ∀ k, (S k).length ≤ L) :
    ∀ k, ((TM2.stepAux q v S).stk k).length ≤ L+stackWeight q := by
  induction q using stmtStRec generalizing v S L with
  | run k o q ih =>
    rw [step_run,stackWeight_run]
    intro j
    exact (ih _ _ (L+1) (updated_length o v S L hS) j).trans_eq (by omega)
  | load f q ih => exact ih (f v) S L hS
  | branch f q r iq ir =>
    cases hh : f v with
    | false =>
      simp only [TM2.stepAux,hh,Bool.cond_false,stackWeight]
      exact fun j => (ir v S L hS j).trans (by omega)
    | true =>
      simp only [TM2.stepAux,hh,Bool.cond_true,stackWeight]
      exact fun j => (iq v S L hS j).trans (by omega)
  | goto => simpa [TM2.stepAux,stackWeight] using hS
  | halt => simpa [TM2.stepAux,stackWeight] using hS

theorem step_time (l : Λ) (v : σ) (S : ∀ k, List (Γ k))
    (a : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ) (L C : ℕ)
    (ha : TrCfg ⟨some l,v,S⟩ a) (hS : ∀ k, (S k).length ≤ L)
    (hC : stackWeight (M l)+1 ≤ C) :
    ∃ u b, u ≤ C*(2*(L+C)+4) ∧ TrCfg (TM2.stepAux (M l) v S) b ∧
      exec (TM1.step (tr M)) u a = some b := by
  obtain ⟨T,hT⟩ := ha
  obtain ⟨u,b,hu,hb,he⟩ := continuation_time M (M l) v S T L hT hS
  refine ⟨u+1,b,?_,hb,?_⟩
  · have hm : 2*(L+stackWeight (M l))+3 ≤ 2*(L+C)+4 := by omega
    have hm' : stackWeight (M l)*(2*(L+stackWeight (M l))+3) ≤
        stackWeight (M l)*(2*(L+C)+4) := Nat.mul_le_mul_left _ hm
    calc u+1 ≤ (stackWeight (M l)+1)*(2*(L+C)+4) := by linarith
         _ ≤ _ := Nat.mul_le_mul_right _ hC
  · simpa only [exec,TM1.step,tr,Option.map_some,Option.bind_some] using he

/-- A bounded TM2 run on stacks of initial length <=L is simulated by Mathlib's
single tape TM1 interpreter in at most C*t*(2*(L+C*t)+4) macro-transitions.
C is a fixed syntactic maximum over the finite program, not input advice. -/
theorem execution_time [Inhabited Λ] (F : Finset Λ) (hF : TM2.Supports M F)
    (C : ℕ) (hC : ∀ l ∈ F, stackWeight (M l)+1 ≤ C)
    (t : ℕ) (a b : TM2.Cfg Γ Λ σ)
    (a' : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ) (L : ℕ)
    (ha : a.l ∈ Finset.insertNone F) (hS : ∀ k, (a.stk k).length ≤ L)
    (htr : TrCfg a a') (hr : exec (TM2.step M) t a = some b) :
    ∃ u b', u ≤ C*t*(2*(L+C*t)+4) ∧ TrCfg b b' ∧
      exec (TM1.step (tr M)) u a' = some b' := by
  induction t generalizing L a a' with
  | zero =>
    simp only [exec,Option.some.injEq] at hr
    subst b
    exact ⟨0,a',by omega,htr,rfl⟩
  | succ t ih =>
    obtain ⟨l,v,S⟩ := a
    cases l with
    | none => simp [exec,TM2.step] at hr
    | some l =>
      have hl := Finset.some_mem_insertNone.mp ha
      obtain ⟨u₀,c',hu₀,hc',he₀⟩ := step_time M l v S a' L C htr hS (hC l hl)
      have hnext : (TM2.stepAux (M l) v S).l ∈ Finset.insertNone F :=
        TM2.step_supports M hF (by rfl) ha
      have hlen : ∀ k, ((TM2.stepAux (M l) v S).stk k).length ≤ L+C := by
        intro k
        exact (statement_length (M l) v S L hS k).trans (by have := hC l hl; omega)
      change exec (TM2.step M) t (TM2.stepAux (M l) v S) = some b at hr
      obtain ⟨u,b',hu,hb',he⟩ := ih _ _ (L+C) hnext hlen hc' hr
      refine ⟨u₀+u,b',?_,hb',exec_trans he₀ he⟩
      have hu₀' : u₀ ≤ C*(2*(L+C*(t+1))+4) := by
        apply hu₀.trans
        apply Nat.mul_le_mul_left
        have : C ≤ C*(t+1) := by simpa using Nat.mul_le_mul_left C (show 1 ≤ t+1 by omega)
        omega
      have hu' : u ≤ C*t*(2*(L+C*(t+1))+4) := by
        convert hu using 1 ; ring
      calc u₀+u ≤ C*(2*(L+C*(t+1))+4)+C*t*(2*(L+C*(t+1))+4) := Nat.add_le_add hu₀' hu'
           _ = _ := by ring

theorem halts (a : TM2.Cfg Γ Λ σ) (a' : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ)
    (htr : TrCfg a a') (ha : TM2.step M a = none) : TM1.step (tr M) a' = none := by
  obtain ⟨l,v,S⟩ := a
  cases l with
  | none => cases htr; rfl
  | some l => simp [TM2.step] at ha

end RationalHitting.TMTime.StackToOne

namespace RationalHitting.TMTime.FiniteStates
open Turing
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] [DecidableEq Λ]

lemma stateDecode_encode (S : Finset Λ) (q : Λ) (hq : q∈S) :
    stateDecode S (stateEncode S q)=q := by
  by_cases h : q=default
  · simp [stateEncode,stateDecode,h]
  · simp [stateEncode,stateDecode,h,hq]

lemma step_cfg (M : TM0.Machine Γ Λ) (S : Finset Λ) (a : TM0.Cfg Γ Λ) (ha : a.q∈S) :
    TM0.step (machine M S) (cfg S a) = (TM0.step M a).map (cfg S) := by
  rcases a with ⟨q,T⟩
  simp only [TM0.step,machine,cfg,stateDecode_encode S q ha,Option.map_map]
  rfl

lemma execution (M : TM0.Machine Γ Λ) (S : Finset Λ) (hs : TM0.Supports M (S : Set Λ))
    (t : ℕ) (a b : TM0.Cfg Γ Λ) (ha : a.q∈S)
    (hr : exec (TM0.step M) t a=some b) :
    exec (TM0.step (machine M S)) t (cfg S a)=some (cfg S b) := by
  induction t generalizing a with
  | zero => simpa [exec] using congrArg (Option.map (cfg S)) hr
  | succ t ih =>
    cases he : TM0.step M a with
    | none => simp [exec,he] at hr
    | some c =>
      have hc : c.q∈S := TM0.step_supports M hs he ha
      have hr' : exec (TM0.step M) t c=some b := by simpa [exec,he] using hr
      simp only [exec,step_cfg M S a ha,he,Option.map_some,Option.bind_some]
      exact ih c hc hr'

lemma run_support.{v_1, v_2} {Γ : Type v_1} {Λ : Type v_2}
  [Inhabited Γ] [Inhabited Λ] [DecidableEq Λ] (M : Turing.TM0.Machine Γ Λ) (S : Finset Λ)
  (hs : Turing.TM0.Supports M ↑S) (t : ℕ) (a b : Turing.TM0.Cfg Γ Λ) (ha : a.q ∈ S)
  (hr : RationalHitting.TMTime.exec (Turing.TM0.step M) t a = some b) : b.q ∈ S := by
  induction t generalizing a with
  | zero => simp only [exec,Option.some.injEq] at hr; subst b; exact ha
  | succ t ih =>
    cases he : TM0.step M a with
    | none => simp [exec,he] at hr
    | some c => exact ih c (TM0.step_supports M hs he ha) (by simpa [exec,he] using hr)

/-- Finite-support compression has no transition or tape overhead. -/
theorem finite_machine (M : TM0.Machine Γ Λ) (S : Finset Λ)
    (hs : TM0.Supports M (S : Set Λ)) :
    ∃ (m : ℕ) (G : TM0.Machine Γ (Fin (m+1))), ∀ (l : List Γ) (t : ℕ) (a : TM0.Cfg Γ Λ),
      exec (TM0.step M) t (TM0.init l)=some a → TM0.step M a=none →
      ∃ b : TM0.Cfg Γ (Fin (m+1)), exec (TM0.step G) t (TM0.init l)=some b ∧
        TM0.step G b=none ∧ b.Tape=a.Tape := by
  refine ⟨Fintype.card ↥S,machine M S,?_⟩
  intro l t a hr hh
  have hi : (TM0.init l).q∈S := hs.1
  refine ⟨cfg S a,?_,?_,rfl⟩
  · simpa only [cfg_init] using execution M S hs t (TM0.init l) a hi hr
  · rw [step_cfg M S a (run_support M S hs t _ _ hi hr),hh,Option.map_none]

end RationalHitting.TMTime.FiniteStates

/-! Quantitative finite-control compilation of stack programs,
with an explicit tape encoding. -/

end OAI
end

section
-- module Solutions.OAIQW_RationalHitting.FiniteCompiler
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage.Compiler
open Turing RationalHitting.TMTime
open scoped BigOperators
variable {K : Type} [DecidableEq K]

lemma stackConstant_bound (p : Program K) (l : Labels K) (hl : l∈support p) :
    StackToOne.stackWeight (machine p l)+1 ≤ stackConstant p := by
  have hh : StackToOne.stackWeight (machine p l)+1 ≤ ∑ j ∈ support p, (StackToOne.stackWeight (machine p j)+1) :=
    Finset.single_le_sum (f:=fun j => StackToOne.stackWeight (machine p j)+1) (fun _ _ => Nat.zero_le _) hl
  unfold stackConstant
  omega

lemma tapeSupported (p : Program K) :
    TM1.Supports (TM2to1.tr (machine p)) (tapeSupport p) :=
  TM2to1.tr_supports (machine p) (machine_supported p)

end RationalHitting.StackLanguage.Compiler

namespace RationalHitting.TMTime.Alphabet
open Turing
open TM1 TM1to1
variable {Γ Λ σ : Type*} [Inhabited Γ]
variable {n : ℕ} (enc : Γ → List.Vector Bool n) (dec : List.Vector Bool n → Γ)
variable (enc0 : enc default = List.Vector.replicate n false)
variable (encdec : ∀ a, dec (enc a) = a)

include encdec

/-- Alphabet coding adds at most one macrostep per deferred write. -/
theorem continuation_time (M : Λ → TM1.Stmt Γ Λ σ) (q : TM1.Stmt Γ Λ σ)
    (v : σ) (L R : ListBlank Γ) :
    ∃ t ≤ writesWeight q,
      exec (TM1.step (TM1to1.tr enc dec M)) t
        (TM1.stepAux (TM1to1.trNormal dec q) v (TM1to1.trTape' enc0 L R)) =
        some (TM1to1.trCfg enc enc0 (TM1.stepAux q v (Tape.mk' L R))) := by
  induction q generalizing v L R with
  | move d q ih =>
    cases d <;>
      simp only [trNormal,stepAux_move,stepAux,Tape.move_left_mk',Tape.move_right_mk',
        trTape'_move_left enc0,trTape'_move_right enc0,writesWeight] <;> apply ih
  | write f q ih =>
    simp only [trNormal,stepAux_read dec enc0 encdec,stepAux]
    obtain ⟨a,R,rfl⟩ := R.exists_cons
    obtain ⟨t,ht,he⟩ := ih v L (R.cons (f a v))
    refine ⟨t+1,by simpa [writesWeight] using Nat.add_le_add_right ht 1,?_⟩
    rw [exec]
    simp only [TM1.step,Option.bind_some,TM1to1.tr,Tape.mk'_head,ListBlank.head_cons,
      stepAux_write,stepAux_move,trTape'_move_left enc0,ListBlank.head_cons,
      ListBlank.tail_cons]
    simpa only [Tape.write_mk',trTape_mk',ListBlank.cons_head_tail,ListBlank.tail_cons] using he
  | load f q ih =>
    simp only [trNormal,stepAux_read dec enc0 encdec,stepAux,Tape.mk'_head,writesWeight]
    apply ih
  | branch p q r ihq ihr =>
    simp only [trNormal,stepAux_read dec enc0 encdec,stepAux,Tape.mk'_head]
    cases h : p R.head v with
    | false =>
      simp only [Bool.cond_false]
      obtain ⟨t,ht,he⟩ := ihr v L R
      exact ⟨t,ht.trans (Nat.le_max_right _ _),he⟩
    | true =>
      simp only [Bool.cond_true]
      obtain ⟨t,ht,he⟩ := ihq v L R
      exact ⟨t,ht.trans (Nat.le_max_left _ _),he⟩
  | goto f =>
    refine ⟨0,by simp [writesWeight],?_⟩
    simp only [exec,trNormal,stepAux_read dec enc0 encdec,stepAux,trCfg,trTape_mk',Option.map_some,Tape.mk'_head]
  | halt =>
    refine ⟨0,by simp [writesWeight],?_⟩
    simp only [exec,trNormal,stepAux,trCfg,trTape_mk',Option.map_none]

/-- Linear macrostep time overhead for the finite-alphabet compiler. Physical
moves and reads are subsequently counted by the quantitative TM1->TM0 compiler. -/
theorem execution_time [Inhabited Λ] (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ)
    (hs : TM1.Supports M S) (C : ℕ) (hC : ∀ l ∈ S, writesWeight (M l)+1 ≤ C)
    (t : ℕ) (a b : TM1.Cfg Γ Λ σ) (ha : a.l ∈ Finset.insertNone S)
    (hr : exec (TM1.step M) t a = some b) :
    ∃ u ≤ C*t, exec (TM1.step (TM1to1.tr enc dec M)) u
      (TM1to1.trCfg enc enc0 a) = some (TM1to1.trCfg enc enc0 b) := by
  induction t generalizing a with
  | zero =>
    simp only [exec,Option.some.injEq] at hr
    subst b
    exact ⟨0,by omega,rfl⟩
  | succ t ih =>
    obtain ⟨l,v,T⟩ := a
    cases l with
    | none => simp [exec,TM1.step] at hr
    | some l =>
      obtain ⟨L,R,rfl⟩ := T.exists_mk'
      have hl : l ∈ S := Finset.some_mem_insertNone.mp ha
      have hn : (TM1.stepAux (M l) v (Tape.mk' L R)).l ∈ Finset.insertNone S :=
        TM1.step_supports M hs (by rfl) ha
      change exec (TM1.step M) t (TM1.stepAux (M l) v (Tape.mk' L R)) = some b at hr
      obtain ⟨u,hu,he⟩ := ih _ hn hr
      obtain ⟨w,hw,hwx⟩ := continuation_time enc dec enc0 encdec M (M l) v L R
      have hx : exec (TM1.step (TM1to1.tr enc dec M)) (w+1)
          (TM1to1.trCfg enc enc0 ⟨some l,v,Tape.mk' L R⟩) =
          some (TM1to1.trCfg enc enc0 (TM1.stepAux (M l) v (Tape.mk' L R))) := by
        simpa only [exec,TM1.step,trCfg,Option.map_some,Option.bind_some,tr,trTape_mk'] using hwx
      refine ⟨(w+1)+u,?_,exec_trans hx he⟩
      have hb := hC l hl
      linarith

omit encdec in
theorem halts.{v_1, v_2, v_3} {Γ : Type v_1} {Λ : Type v_2} {σ : Type v_3}
  [Inhabited Γ] {n : ℕ} (enc : Γ → List.Vector Bool n) (dec : List.Vector Bool n → Γ)
  (enc0 : enc default = List.Vector.replicate n false) (_encdec : ∀ (a : Γ), dec (enc a) = a)
  (M : Λ → Turing.TM1.Stmt Γ Λ σ) (a : Turing.TM1.Cfg Γ Λ σ) (ha : Turing.TM1.step M a = none) :
  Turing.TM1.step (Turing.TM1to1.tr enc dec M) (Turing.TM1to1.trCfg enc enc0 a) = none := by
  rcases a with ⟨l,v,T⟩
  cases l <;> simp_all [TM1.step,trCfg]

end RationalHitting.TMTime.Alphabet

namespace RationalHitting.TMTime.Alphabet
open Turing
lemma compiled_init {Γ Λ σ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]
    {b : ℕ} (enc : Γ → List.Vector Bool b) (h0 : enc default=List.Vector.replicate b false)
    (w : List Γ) :
    TM1to1.trCfg enc h0 (TM1.init w : TM1.Cfg Γ Λ σ)=
      TM1.init (w.flatMap (fun a => (enc a).toList)) := by
  simp [TM1to1.trCfg,TM1.init,Tape.mk₁,Tape.mk₂,TM1to1.trTape_mk',TM1to1.trTape']
  rfl
end RationalHitting.TMTime.Alphabet

namespace RationalHitting.StackLanguage.Compiler
open Turing RationalHitting.TMTime
open scoped BigOperators
variable {K : Type} [DecidableEq K] [Fintype K]

/- The alphabet is finite because the number of stacks is fixed. -/

/-- Polynomial-time compilation to a binary finite-state TM0,
preserving an explicit fixed block encoding. -/

theorem binary_compilation (p : Program K) :
    ∃ (b : ℕ) (enc : TapeAlphabet K → List.Vector Bool b)
      (dec : List.Vector Bool b → TapeAlphabet K)
      (h0 : enc default=List.Vector.replicate b false),
      (∀ a,dec (enc a)=a) ∧
      ∃ (m : ℕ) (G : TM0.Machine Bool (Fin (m+1))) (C : ℕ), 0<C ∧
      ∀ (k : K) (w : List Bool) (v : Store K) (t : ℕ),
        Eval p (Function.update (fun _ => []) k w) v t →
        ∃ u ≤ C*(w.length+t+3)^2, ∃ a,
          exec (TM0.step G) u (TM0.init ((TM2to1.trInit k w).flatMap (fun z => (enc z).toList)))=some a ∧
          TM0.step G a=none ∧
          ∃ c : TM1.Cfg (TapeAlphabet K) (TapeLabels K) (Option Bool),
            TM2to1.TrCfg (⟨none,none,v⟩ : TM2.Cfg (fun _ : K => Bool) (Labels K) (Option Bool)) c ∧
            a.Tape=TM1to1.trTape h0 c.Tape := by
  classical
  obtain ⟨b,enc,dec,h0,hd⟩ := TM1to1.exists_enc_dec (Γ:=TapeAlphabet K)
  let M := TM2to1.tr (machine p)
  let F := tapeSupport p
  have hF : TM1.Supports M F := tapeSupported p
  let N := TM1to1.tr enc dec M
  let H := TM1to1.trSupp M F
  have hH : TM1.Supports N H := TM1to1.tr_supports enc dec M hF
  let A := stackConstant p
  let B := 1+∑ l ∈ F, (Alphabet.writesWeight (M l)+1)
  let D := 1+∑ l ∈ H, OneToZero.weight (N l)
  have hA : 1≤A := by simp [A,stackConstant]
  have hB : 1≤B := by simp [B]
  have hD : 1≤D := by simp [D]
  have hbnd : ∀ l ∈ F, Alphabet.writesWeight (M l)+1≤B := by
    intro l hl
    have hh := Finset.single_le_sum (f:=fun j => Alphabet.writesWeight (M j)+1)
      (fun _ _ => Nat.zero_le _) hl
    exact hh.trans (Nat.le_add_left _ _)
  have hdnd : ∀ l ∈ H, OneToZero.weight (N l)≤D := by
    intro l hl
    have hh := Finset.single_le_sum (f:=fun j => OneToZero.weight (N j))
      (fun _ _ => Nat.zero_le _) hl
    exact hh.trans (Nat.le_add_left _ _)
  let S := TM1to0.trStmts N H
  have hs : TM0.Supports (TM1to0.tr N) (S : Set (TM1to0.Λ' N)) := TM1to0.tr_supports N hH
  obtain ⟨m,G,hG⟩ := FiniteStates.finite_machine (TM1to0.tr N) S hs
  refine ⟨b,enc,dec,h0,hd,m,G,10*D*B*(A+1)^2,by positivity,?_⟩
  intro k w v t he
  let a₂ : TM2.Cfg (fun _ : K => Bool) (Labels K) (Option Bool) := TM2.init k w
  let b₂ : TM2.Cfg (fun _ : K => Bool) (Labels K) (Option Bool) := ⟨none,none,v⟩
  let a₁ : TM1.Cfg (TapeAlphabet K) (TapeLabels K) (Option Bool) := TM1.init (TM2to1.trInit k w)
  have hr : exec (TM2.step (machine p)) (t+2) a₂=some b₂ := complete_run he
  have hlen : ∀ j, (a₂.stk j).length≤w.length := by
    intro j
    simp only [a₂,TM2.init]
    by_cases hj : j=k <;> simp [hj]
  obtain ⟨u,c,hu,htr,hx⟩ := StackToOne.execution_time (machine p) (support p)
    (machine_supported p) A (stackConstant_bound p) (t+2) a₂ b₂ a₁ w.length
    (Finset.some_mem_insertNone.mpr (machine_supported p).1) hlen
    (TM2to1.trCfg_init (Γ:=fun _ : K => Bool) (Λ:=Labels K) (σ:=Option Bool) k w) hr
  have hhal : TM1.step M c=none := StackToOne.halts (machine p) b₂ c htr rfl
  obtain ⟨u',hu',hx'⟩ := Alphabet.execution_time enc dec h0 hd M F hF B hbnd u a₁ c
    (Finset.some_mem_insertNone.mpr hF.1) hx
  have hi : TM1to1.trCfg enc h0 a₁ =
      TM1.init ((TM2to1.trInit k w).flatMap (fun z => (enc z).toList)) :=
    Alphabet.compiled_init enc h0 _
  rw [hi] at hx'
  have hh' := Alphabet.halts enc dec h0 hd M c hhal
  obtain ⟨u'',hu'',hx''⟩ := OneToZero.execution_time N H hH D hdnd u'
    (TM1.init ((TM2to1.trInit k w).flatMap (fun z => (enc z).toList)))
    (TM1to1.trCfg enc h0 c) (Finset.some_mem_insertNone.mpr hH.1) hx'
  have hz : TM1to0.trCfg N (TM1.init ((TM2to1.trInit k w).flatMap (fun z => (enc z).toList)))=
      TM0.init ((TM2to1.trInit k w).flatMap (fun z => (enc z).toList)) := rfl
  rw [hz] at hx''
  obtain ⟨a,ha,hh,htape⟩ := hG _ u'' _ hx'' (OneToZero.halts N _ hh')
  refine ⟨u'',?_,a,ha,hh,c,htr,htape⟩
  have hx₁ : t+2≤w.length+t+3 := by omega
  have hx₂ : w.length+A*(t+2)≤(A+1)*(w.length+t+3) := by linarith only [Nat.zero_le (A*w.length)]
  have hx₃ : 2*(w.length+A*(t+2))+4≤4*(A+1)*(w.length+t+3) := by nlinarith only [hx₂,hA,Nat.zero_le w.length,Nat.zero_le t]
  calc u'' ≤ D*u' := hu''
       _ ≤ D*(B*u) := Nat.mul_le_mul_left _ hu'
       _ ≤ D*(B*(A*(t+2)*(2*(w.length+A*(t+2))+4))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
       _ ≤ D*(B*(A*(w.length+t+3)*(4*(A+1)*(w.length+t+3)))) :=
         Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx₁) hx₃))
       _ ≤ 10*D*B*(A+1)^2*(w.length+t+3)^2 := by nlinarith [Nat.zero_le (D*B*(w.length+t+3)^2)]

end RationalHitting.StackLanguage.Compiler

namespace RationalHitting.TMTime.OneToZero
open Turing
open scoped BigOperators

lemma supports_univ {Γ Λ σ : Type*} [Fintype Λ] (q : TM1.Stmt Γ Λ σ) :
    TM1.SupportsStmt Finset.univ q := by
  induction q <;> simp_all [TM1.SupportsStmt]

/-- Every fixed finite-control TM1 has an ordinary finite-state TM0 compiling
all runs at a fixed linear cost and preserving the literal tape. -/
theorem finite_compiler {Γ Λ σ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]
    [Fintype Λ] [Fintype σ] (M : Λ → TM1.Stmt Γ Λ σ) :
    ∃ (m : ℕ) (G : TM0.Machine Γ (Fin (m+1))) (C : ℕ), 0<C ∧
      ∀ (w : List Γ) (t : ℕ) (a : TM1.Cfg Γ Λ σ),
        exec (TM1.step M) t (TM1.init w)=some a → TM1.step M a=none →
        ∃ u≤C*t, ∃ b : TM0.Cfg Γ (Fin (m+1)),
          exec (TM0.step G) u (TM0.init w)=some b ∧ TM0.step G b=none ∧ b.Tape=a.Tape := by
  classical
  let F : Finset Λ := Finset.univ
  have hs : TM1.Supports M F := ⟨Finset.mem_univ _,fun q _ => supports_univ (M q)⟩
  let S := TM1to0.trStmts M F
  have hs' : TM0.Supports (TM1to0.tr M) (S : Set (TM1to0.Λ' M)) := TM1to0.tr_supports M hs
  obtain ⟨m,G,hG⟩ := FiniteStates.finite_machine (TM1to0.tr M) S hs'
  let C := 1+∑ q∈F, weight (M q)
  have hC : ∀ q∈F, weight (M q)≤C := by
    intro q hq
    exact (Finset.single_le_sum (f:=fun q => weight (M q)) (fun _ _ => Nat.zero_le _) hq).trans (Nat.le_add_left _ _)
  refine ⟨m,G,C,by simp [C],?_⟩
  intro w t a hr hh
  obtain ⟨u,hu,hx⟩ := execution_time M F hs C hC t (TM1.init w) a
    (Finset.some_mem_insertNone.mpr hs.1) hr
  have hi : TM1to0.trCfg M (TM1.init w)=TM0.init w := rfl
  rw [hi] at hx
  obtain ⟨b,hb,hhb,ht⟩ := hG w u _ hx (halts M a hh)
  exact ⟨u,hu,b,hb,hhb,ht⟩

end RationalHitting.TMTime.OneToZero

/-! Raw unary input adapter for the finite block-coded stack compiler.
The alphabet is exactly Fin 4. No list-processing oracle is an instruction. -/

end OAI
end

section
-- module Solutions.OAIQW_RationalHitting.InputAdapter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.TMTime.InputAdapter
open Turing

lemma stepAux_writeBits (bs : List Bool) (q : Stmt) (v : V) (L R : List A) :
    TM1.stepAux (writeBits bs q) v (Tape.mk₂ L R)=
      TM1.stepAux q v (Tape.mk₂ ((bs.map bit).reverse++L) (R.drop bs.length)) := by
  induction bs generalizing L R with
  | nil => simp [writeBits]
  | cons b bs ih =>
    simp only [writeBits,TM1.stepAux,write₂,right₂,ih,List.map_cons,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.length_cons]
    have hd : R.tail.drop bs.length = R.drop (bs.length+1) := by
      rw [←List.drop_one,List.drop_drop]
      simp [Nat.add_comm]
    rw [hd]

lemma scan_right (F : Q → Stmt) (q : Q) (v : V) (l L R : List A)
    (h : ∀ a∈l, ∀ L R, TM1.step F (⟨some q,v,Tape.mk₂ L (a::R)⟩ : Cfg)=
      some ⟨some q,v,Tape.mk₂ (a::L) R⟩) :
    exec (TM1.step F) l.length (⟨some q,v,Tape.mk₂ L (l++R)⟩ : Cfg)=
      some ⟨some q,v,Tape.mk₂ (l.reverse++L) R⟩ := by
  induction l generalizing L R with
  | nil => simp []
  | cons a l ih =>
    have hs := h a (by simp) L (l++R)
    simp only [List.cons_append,List.length_cons,exec,hs,Option.bind_some]
    simpa [List.reverse_cons,List.append_assoc] using ih (a::L) R (fun b hb => h b (by simp [hb]))

lemma scan_left (F : Q → Stmt) (q r : Q) (v : V) (l L R : List A)
    (hF : F q=leftTo q r) (hl : ∀ a∈l, a≠3) :
    exec (TM1.step F) (l.length+1) (⟨some q,v,Tape.mk₂ (l++3::L) R⟩ : Cfg)=
      some ⟨some r,v,Tape.mk₂ L (3::l.reverse++R)⟩ := by
  induction l generalizing R with
  | nil =>
    simp [exec,TM1.step,hF,leftTo,jump,TM1.stepAux,Tape.mk₂]
  | cons a l ih =>
    have ha := hl a (by simp)
    have hh := ih (a::R) (fun b hb => hl b (by simp [hb]))
    have hs : TM1.step F (⟨some q,v,Tape.mk₂ ((a::l)++3::L) R⟩ : Cfg)=
        some ⟨some q,v,Tape.mk₂ (l++3::L) (a::R)⟩ := by
      simp [TM1.step,hF,leftTo,TM1.stepAux,beq_eq_false_iff_ne.mpr ha,jump]
    change (TM1.step F _).bind (exec (TM1.step F) (l.length+1)) = _
    rw [hs,Option.bind_some]
    simpa [List.reverse_cons,List.append_assoc] using hh

lemma process (code : Bool → Bool → List Bool) (x f b : Bool) (xs out : List Bool) (k : ℕ) :
    exec (TM1.step (M code)) (2*k+2*out.length+(code f x).length+7)
      (invariant (x::xs) k out f b)=
      some (invariant xs (k+1) (out++code f x) false x) := by
  let X := xs.map raw
  let O := out.map bit
  let Z := List.replicate (k+1) (0:A)
  let c := code f x
  let C := c.map bit
  have h1 : exec (TM1.step (M code)) 1 (invariant (x::xs) k out f b)=
      some (state 2 f x (3::X) (Z++3::O++[3])) := by
    cases x <;> simp [exec,TM1.step,TM1.stepAux,M,invariant,state,raw,jump,move,X,O,Z,
      List.replicate_succ]
  have h2 : exec (TM1.step (M code)) Z.length (state 2 f x (3::X) (Z++3::O++[3]))=
      some (state 2 f x (Z.reverse++3::X) (3::O++[3])) := by
    simp only [state,List.append_assoc,List.cons_append]
    apply scan_right
    intro a ha L R
    have ha0 : a=0 := by simpa [Z] using ha
    subst a
    simp [TM1.step,TM1.stepAux,M,jump,move]
  have h3 : exec (TM1.step (M code)) 1 (state 2 f x (Z.reverse++3::X) (3::O++[3]))=
      some (state 3 f x (3::Z.reverse++3::X) (O++[3])) := by
    simp [exec,state,TM1.step,TM1.stepAux,M,jump,move]
  have h4 : exec (TM1.step (M code)) O.length (state 3 f x (3::Z.reverse++3::X) (O++[3]))=
      some (state 3 f x (O.reverse++3::Z.reverse++3::X) [3]) := by
    simp only [state,List.append_assoc,List.cons_append]
    apply scan_right
    intro a ha L R
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    simp [TM1.step,TM1.stepAux,M,jump,move,beq_eq_false_iff_ne.mpr (bit_ne_three y)]
  have h5 : exec (TM1.step (M code)) 1 (state 3 f x (O.reverse++3::Z.reverse++3::X) [3])=
      some (state 4 false x (C.reverse++O.reverse++3::Z.reverse++3::X) [3]) := by
    cases f <;> cases x <;>
      simp [exec,state,TM1.step,M,TM1.stepAux,stepAux_writeBits,write₂,head₂,jump,
        List.append_assoc,C,c]
  have h6 : exec (TM1.step (M code)) ((O++C).length+1)
      (state 4 false x (C.reverse++O.reverse++3::Z.reverse++3::X) [3])=
      some (state 5 false x (Z.reverse++3::X) (3::(O++C)++[3])) := by
    have hn : ∀ a ∈ (O++C).reverse, a≠3 := by
      intro a ha
      rcases List.mem_append.mp (List.mem_reverse.mp ha) with ho|hc
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ho
        exact bit_ne_three y
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
        exact bit_ne_three y
    simpa only [state,List.reverse_reverse,List.reverse_append,List.append_assoc,List.cons_append,
      List.length_reverse,List.length_append,Nat.add_comm] using
      scan_left (M code) 4 5 (false,x) (O++C).reverse (Z.reverse++3::X) [3] rfl hn
  have h7 : exec (TM1.step (M code)) (Z.length+1)
      (state 5 false x (Z.reverse++3::X) (3::(O++C)++[3]))=
      some (invariant xs (k+1) (out++code f x) false x) := by
    have hn : ∀ a∈Z.reverse, a≠3 := by
      intro a ha
      have ha0 : a=0 := by simpa [Z] using ha
      subst a
      decide
    have hh := scan_left (M code) 5 1 (false,x) Z.reverse X (3::(O++C)++[3]) rfl hn
    dsimp [state,invariant,X,Z,O,C,c] at hh ⊢
    simp only [List.reverse_replicate,List.map_append] at hh ⊢
    simp only [List.cons_append,List.append_assoc] at hh ⊢
    exact hh
  have he := exec_trans (exec_trans (exec_trans (exec_trans (exec_trans
    (exec_trans h1 h2) h3) h4) h5) h6) h7
  have ht : 2*k+2*out.length+(code f x).length+7 =
      1+Z.length+1+O.length+1+((O++C).length+1)+(Z.length+1) := by
    simp [Z,O,C,c,List.length_append]
    omega
  rw [ht]
  exact he

lemma all_process (code : Bool → Bool → List Bool) (xs out : List Bool) (k : ℕ) (f b : Bool) :
    ∃ f' b', exec (TM1.step (M code)) (cost code f xs k out.length)
      (invariant xs k out f b)=
      some (invariant [] (k+xs.length) (out++emit code f xs) f' b') := by
  induction xs generalizing out k f b with
  | nil => exact ⟨f,b,by simp [cost,emit]⟩
  | cons x xs ih =>
    obtain ⟨f',b',hh⟩ := ih (out++code f x) (k+1) false x
    refine ⟨f',b',?_⟩
    have he := exec_trans (process code x f b xs out k) hh
    simpa [cost,emit,List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using he

lemma emit_length (code : Bool → Bool → List Bool) (B : ℕ)
    (hb : ∀ f x, (code f x).length≤B) (f : Bool) (xs : List Bool) :
    (emit code f xs).length≤B*xs.length := by
  induction xs generalizing f with
  | nil => simp [emit]
  | cons x xs ih =>
    simp only [emit,List.length_append,List.length_cons]
    have hh := ih false
    have hc := hb f x
    linarith

lemma cost_bound (code : Bool → Bool → List Bool) (B : ℕ)
    (hb : ∀ f x, (code f x).length≤B) (f : Bool) (xs : List Bool) (k L : ℕ) :
    cost code f xs k L ≤ xs.length*(2*(k+xs.length)+2*(L+B*xs.length)+B+7) := by
  induction xs generalizing f k L with
  | nil => simp [cost]
  | cons x xs ih =>
    have hh := ih false (k+1) (L+(code f x).length)
    have hc := hb f x
    simp only [cost,List.length_cons]
    calc
      _ ≤ 2*k+2*L+(code f x).length+7 +
          xs.length*(2*((k+1)+xs.length)+2*((L+(code f x).length)+B*xs.length)+B+7) :=
        Nat.add_le_add_left hh _
      _ ≤ 2*(k+(xs.length+1))+2*(L+B*(xs.length+1))+B+7 +
          xs.length*(2*(k+(xs.length+1))+2*(L+B*(xs.length+1))+B+7) := by
        apply Nat.add_le_add
        · nlinarith
        · apply Nat.mul_le_mul_left
          linarith
      _ = _ := by ring

lemma clear_blanks (O : List A) (k : ℕ) :
    Tape.mk₂ (List.replicate k (0:A)) (O++[0])=Tape.mk₁ O := by
  unfold Tape.mk₂ Tape.mk₁
  have hL : ListBlank.mk (List.replicate k (0:A))=ListBlank.mk [] :=
    Quotient.sound (Or.inr ⟨k,by simp⟩)
  have hR : ListBlank.mk (O++[(0:A)])=ListBlank.mk O :=
    Quotient.sound (Or.inr ⟨1,by rfl⟩)
  rw [hL,hR]
  rfl

lemma scan_six_zero (code : Bool → Bool → List Bool) (f b : Bool) (L R : List A) :
    TM1.step (M code) (state 6 f b L (0::R))=some (state 6 f b (0::L) R) := by
  simp [state,TM1.step,TM1.stepAux,M,jump,move]

lemma enter_finish (code : Bool → Bool → List Bool) (out : List Bool) (k : ℕ) (f b : Bool) :
    exec (TM1.step (M code)) 1 (invariant [] k out f b)=
      some (state 6 f b [] (List.replicate (k+2) 0++3::out.map bit++[3])) := by
  simp [exec,invariant,state,TM1.step,M,TM1.stepAux,left_empty,jump,List.replicate_succ]

lemma finish (code : Bool → Bool → List Bool) (out : List Bool) (k : ℕ) (f b : Bool) :
    exec (TM1.step (M code)) (k+2*out.length+7) (invariant [] k out f b)=
      some ⟨none,(f,b),Tape.mk₁ (out.map bit)⟩ := by
  let O := out.map bit
  let Z := List.replicate (k+2) (0:A)
  have h1 : exec (TM1.step (M code)) 1 (invariant [] k out f b)=
      some (state 6 f b [] (Z++3::O++[3])) := by
    simpa only [Z,O] using enter_finish code out k f b
  have h2 : exec (TM1.step (M code)) Z.length (state 6 f b [] (Z++3::O++[3]))=
      some (state 6 f b Z.reverse (3::O++[3])) := by
    have hh := scan_right (M code) 6 (f,b) Z [] (3::O++[3]) (by
      intro a ha L R
      have ha0 : a=0 := by simpa [Z] using ha
      subst a
      exact scan_six_zero code f b L R)
    dsimp [state] at hh ⊢
    simpa only [List.append_nil,List.append_assoc,List.cons_append] using hh

  have h3 : exec (TM1.step (M code)) 1 (state 6 f b Z.reverse (3::O++[3]))=
      some (state 7 f b (3::Z.reverse) (O++[3])) := by
    simp [exec,state,TM1.step,TM1.stepAux,M,jump,move]
  have h4 : exec (TM1.step (M code)) O.length (state 7 f b (3::Z.reverse) (O++[3]))=
      some (state 7 f b (O.reverse++3::Z.reverse) [3]) := by
    apply scan_right
    intro a ha L R
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    simp [TM1.step,TM1.stepAux,M,jump,move,beq_eq_false_iff_ne.mpr (bit_ne_three y)]
  have h5 : exec (TM1.step (M code)) 1 (state 7 f b (O.reverse++3::Z.reverse) [3])=
      some (state 8 f b (O.reverse++3::Z.reverse) [0]) := by
    simp [exec,state,TM1.step,TM1.stepAux,M,jump]
  have h6 : exec (TM1.step (M code)) (O.length+1)
      (state 8 f b (O.reverse++3::Z.reverse) [0])=
      some (state 9 f b Z.reverse (3::O++[0])) := by
    simpa [state,List.reverse_reverse] using
      scan_left (M code) 8 9 (f,b) O.reverse Z.reverse [0] rfl (by
        intro a ha
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
        exact bit_ne_three y)
  have h7 : exec (TM1.step (M code)) 1 (state 9 f b Z.reverse (3::O++[0]))=
      some (⟨none,(f,b),Tape.mk₁ O⟩ : Cfg) := by
    have hc : Tape.mk₂ (0::Z.reverse) (O++[0])=Tape.mk₁ O := by
      have hz : Z.reverse=List.replicate (k+2) (0:A) := by simp only [Z,List.reverse_replicate]
      rw [hz,←List.replicate_succ]
      exact clear_blanks O (k+3)
    simp [exec,state,TM1.step,TM1.stepAux,M,hc]
  have he := exec_trans (exec_trans (exec_trans (exec_trans (exec_trans
    (exec_trans h1 h2) h3) h4) h5) h6) h7
  have ht : k+2*out.length+7 = 1+Z.length+1+O.length+1+(O.length+1)+1 := by
    simp [Z,O]
    omega
  rw [ht]
  exact he

lemma scan_zero_raw (code : Bool → Bool → List Bool) (x : Bool) (v : V) (L R : List A) :
    TM1.step (M code) (⟨some 0,v,Tape.mk₂ L (raw x::R)⟩ : Cfg)=
      some ⟨some 0,v,Tape.mk₂ (raw x::L) R⟩ := by
  simp [TM1.step,TM1.stepAux,M,jump,move,beq_eq_false_iff_ne.mpr (raw_ne_zero x)]

lemma start_markers (code : Bool → Bool → List Bool) (w : List Bool) (v : V) :
    exec (TM1.step (M code)) 1 (⟨some 0,v,Tape.mk₂ (w.map raw) []⟩ : Cfg)=
      some (invariant w 0 [] true false) := by
  simp [exec,TM1.step,M,TM1.stepAux,jump,state,invariant,Tape.mk₂]

lemma start (code : Bool → Bool → List Bool) (w : List Bool) (v : V) :
    exec (TM1.step (M code)) (w.length+1) (⟨some 0,v,Tape.mk₁ (w.map raw)⟩ : Cfg)=
      some (invariant w.reverse 0 [] true false) := by
  have hh := scan_right (M code) 0 v (w.map raw) [] [] (by
    intro a ha L R
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact scan_zero_raw code x v L R)
  have hs : exec (TM1.step (M code)) w.length (⟨some 0,v,Tape.mk₁ (w.map raw)⟩ : Cfg)=
      some ⟨some 0,v,Tape.mk₂ (w.reverse.map raw) []⟩ := by
    simpa [Tape.mk₁,List.map_reverse] using hh
  exact exec_trans hs (start_markers code w.reverse v)

/-- Literal Fin4 raw input is physically erased; no hidden encoded-input
precondition is used. The macrotransition charge is quadratic; TM1 compilation
adds a fixed multiplicative constant for this one fixed adapter machine. -/
theorem prepare (code : Bool → Bool → List Bool) (B : ℕ)
    (hb : ∀ f x, (code f x).length≤B) (w : List Bool) (v : V) :
    ∃ t ≤ (4*B+12)*(w.length+1)^2, ∃ v',
      exec (TM1.step (M code)) t (⟨some 0,v,Tape.mk₁ (w.map raw)⟩ : Cfg)=
        some ⟨none,v',Tape.mk₁ ((emit code true w.reverse).map bit)⟩ := by
  obtain ⟨f,b,hh⟩ := all_process code w.reverse [] 0 true false
  simp only [Nat.zero_add,List.nil_append,List.length_nil,List.length_reverse] at hh
  have hf := finish code (emit code true w.reverse) w.length f b
  have he := exec_trans (exec_trans (start code w v) hh) hf
  refine ⟨_,?_,(f,b),he⟩
  have ht := cost_bound code B hb true w.reverse 0 0
  have hl := emit_length code B hb true w.reverse
  simp only [List.length_reverse,Nat.zero_add] at ht hl
  calc
    _ ≤ (w.length+1)+w.length*(2*w.length+2*(B*w.length)+B+7)+
        (w.length+2*(B*w.length)+7) := by omega
    _ ≤ (4*B+12)*(w.length+1)^2 := by
      linarith [Nat.zero_le (B*w.length*w.length),Nat.zero_le (B*w.length),
        Nat.zero_le (w.length*w.length)]

end RationalHitting.TMTime.InputAdapter

namespace RationalHitting.TMTime.InputAdapter
open Turing

lemma emit_false (code : Bool → Bool → List Bool) (xs : List Bool) :
    emit code false xs=xs.flatMap (code false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [emit,ih]

lemma stack_encoding {K : Type} [DecidableEq K] (k : K) (b : ℕ)
    (enc : TM2to1.Γ' K (fun _ => Bool) → List.Vector Bool b)
    (w : List Bool) (hw : w≠[]) :
    emit (fun f x => (enc (f,Function.update (fun _ => none) k (some x))).toList) true w.reverse=
      (TM2to1.trInit k w).flatMap (fun a => (enc a).toList) := by
  cases he : w.reverse with
  | nil => simp only [List.reverse_eq_nil_iff] at he; exact False.elim (hw he)
  | cons x xs =>
    unfold TM2to1.trInit
    rw [he]
    change (enc (true,Function.update (fun _ => none) k (some x))).toList ++
      emit (fun f x => (enc (f,Function.update (fun _ => none) k (some x))).toList) false xs =
      (enc (true,Function.update (fun _ => none) k (some x))).toList ++
        ((xs.map (fun a => (false,Function.update (fun _ => none) k (some a)))).flatMap
          (fun a => (enc a).toList))
    rw [emit_false]
    exact congrArg (fun l => (enc (true,Function.update (fun _ => none) k (some x))).toList ++ l)
      (List.flatMap_map (fun a => (false,Function.update (fun _ => none) k (some a)))
        (fun a => (enc a).toList) xs).symm


/-- Real finite TM0 raw-input adapter, at quadratic bit cost, reaching exactly
Mathlib's initial tape for the binary stack simulator, not an assumed encoding. -/
theorem raw_stack_input {K : Type} [DecidableEq K] (k : K) (b : ℕ)
    (enc : TM2to1.Γ' K (fun _ => Bool) → List.Vector Bool b) :
    ∃ (m : ℕ) (G : TM0.Machine A (Fin (m+1))) (C : ℕ), 0<C ∧
      ∀ w : List Bool, w≠[] → ∃ t≤C*(w.length+1)^2, ∃ a : TM0.Cfg A (Fin (m+1)),
        exec (TM0.step G) t (TM0.init (w.map raw))=some a ∧ TM0.step G a=none ∧
        a.Tape=Tape.mk₁ (((TM2to1.trInit k w).flatMap (fun z => (enc z).toList)).map bit) := by
  let code := fun f x => (enc (f,Function.update (fun _ => none) k (some x))).toList
  obtain ⟨m,G,D,hD,hG⟩ := OneToZero.finite_compiler (M code)
  refine ⟨m,G,D*(4*b+12),by positivity,?_⟩
  intro w hw
  obtain ⟨t,ht,v,hx⟩ := prepare code b (by intro f x; simp [code]) w default
  obtain ⟨u,hu,a,ha,hh,he⟩ := hG (w.map raw) t _ hx (by rfl)
  refine ⟨u,hu.trans ?_,a,ha,hh,?_⟩
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left D ht
  · simpa only [TM1.Cfg.Tape,code,stack_encoding k b enc w hw] using he

end RationalHitting.TMTime.InputAdapter

/-! Required reverse interface from a block-coded finite stack simulator to
literal Fin4 output digits. All registers of this transducer are finite. -/

end OAI
end

section
-- module Solutions.OAIQW_RationalHitting.OutputAdapter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.TMTime.OutputAdapter
open Turing

lemma fill_apply {b} (is : List (Fin b)) (w v : Word b) (j : Fin b) :
    fill is w v j=if j∈is then w j else v j := by
  induction is generalizing v with
  | nil => simp [fill]
  | cons i is ih =>
    simp only [fill,List.foldl_cons] at *
    rw [ih]
    by_cases hi : j=i <;> by_cases hj : j∈is <;> simp_all

@[simp] lemma fill_all {b} (w v : Word b) : fill (List.finRange b) w v=w := by
  funext j
  simp [fill_apply]

lemma readBlock_spec {b} (is : List (Fin b)) (w v : Word b) (x : Option Bool)
    (q : Stmt b) (L R : List A) :
    TM1.stepAux (readBlock is q) (v,x) (Tape.mk₂ L (is.map (fun i => bit (w i))++R))=
      TM1.stepAux q (fill is w v,x) (Tape.mk₂ (List.replicate is.length 0++L) R) := by
  induction is generalizing v L with
  | nil => simp [readBlock,fill]
  | cons i is ih =>
    simp only [readBlock,List.map_cons,List.cons_append,TM1.stepAux,head₂,List.headI_cons,
      bit_beq_one,write₂,List.tail_cons,right₂,ih,fill,List.foldl_cons,List.length_cons]
    congr 2
    simp [List.replicate_succ',List.append_assoc]

lemma scan_right {b} (F : Q → Stmt b) (q : Q) (v : V b) (l L R : List A)
    (h : ∀ a∈l, ∀ L R, TM1.step F (state q v L (a::R))=some (state q v (a::L) R)) :
    exec (TM1.step F) l.length (state q v L (l++R))=
      some (state q v (l.reverse++L) R) := by
  induction l generalizing L R with
  | nil => simp
  | cons a l ih =>
    have hs := h a (by simp) L (l++R)
    simp only [List.cons_append,List.length_cons,exec,hs,Option.bind_some]
    simpa [List.reverse_cons,List.append_assoc] using ih (a::L) R (fun z hz => h z (by simp [hz]))

lemma scan_left {b} (F : Q → Stmt b) (q r : Q) (v : V b) (l L R : List A)
    (hF : F q=leftTo q r) (hl : ∀ a∈l, a≠3) :
    exec (TM1.step F) (l.length+1) (state q v (l++3::L) R)=
      some (state r v L (3::l.reverse++R)) := by
  induction l generalizing R with
  | nil => simp [exec,state,TM1.step,hF,leftTo,jump,TM1.stepAux,Tape.mk₂]
  | cons a l ih =>
    have ha := hl a (by simp)
    have hh := ih (a::R) (fun z hz => hl z (by simp [hz]))
    have hs : TM1.step F (state q v ((a::l)++3::L) R)=
        some (state q v (l++3::L) (a::R)) := by
      simp [state,TM1.step,hF,leftTo,TM1.stepAux,beq_eq_false_iff_ne.mpr ha,jump]
    change (TM1.step F _).bind (exec (TM1.step F) (l.length+1)) = _
    rw [hs,Option.bind_some]
    simpa [List.reverse_cons,List.append_assoc] using hh

lemma zeros_cons (k : ℕ) (L : List A) :
    List.replicate k (0:A)++0::L=0::(List.replicate k 0++L) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons 0) ih

lemma consume_some {b} (get : Word b → Option Bool) (w : Word b) (x : Bool)
    (hx : get w=some x) (gap : ℕ) (out : List Bool) (R : List A) (v : V b) :
    exec (TM1.step (M get)) 1 (invariant gap out (block w++R) v)=
      some (state 2 (w,some x) (List.replicate (gap+b) 0++3::out.reverse.map raw++[3]) (3::R)) := by
  rcases v with ⟨va,vo⟩
  simp only [exec,TM1.step,invariant,state,M,TM1.stepAux,write₂,List.tail_cons,right₂,
    block,readBlock_spec,fill_all,List.length_finRange,hx,Option.isSome_some,Bool.cond_true,
    zeros_cons,left₂,jump,Option.bind_some]
  simp only [List.replicate_add,List.append_assoc,Nat.add_comm,List.cons_append]

lemma emit_one {b} (hb : 1≤b) (get : Word b → Option Bool) (w : Word b) (x : Bool)
    (hx : get w=some x) (gap : ℕ) (out : List Bool) (R : List A) (v : V b) :
    exec (TM1.step (M get)) (2*(gap+b)+3) (invariant gap out (block w++R) v)=
      some (invariant (gap+b-1) (out++[x]) R (w,some x)) := by
  let L := out.reverse.map raw++[3]
  let Z := List.replicate (gap+b) (0:A)
  let Z' := List.replicate (gap+b-1) (0:A)
  have h1 := consume_some get w x hx gap out R v
  have h2 : exec (TM1.step (M get)) (gap+b+1)
      (state 2 (w,some x) (Z++3::L) (3::R))=
      some (state 3 (w,some x) L (3::Z++3::R)) := by
    simpa [Z] using scan_left (M get) 2 3 (w,some x) Z L (3::R) rfl (by
      intro a ha
      have hz : a=0 := by exact (List.mem_replicate.mp ha).2
      subst a
      decide)
  have hZ : Z=0::Z' := by
    dsimp [Z,Z']
    have ht : gap+b=(gap+b-1)+1 := by omega
    rw [ht,List.replicate_succ]
    simp only [Nat.add_sub_cancel]
  have h3 : exec (TM1.step (M get)) 1 (state 3 (w,some x) L (3::Z++3::R))=
      some (state 4 (w,some x) (3::raw x::L) (Z'++3::R)) := by
    simp [state,exec,TM1.step,M,TM1.stepAux,jump,move,hZ]
  have h4 : exec (TM1.step (M get)) Z'.length (state 4 (w,some x) (3::raw x::L) (Z'++3::R))=
      some (state 4 (w,some x) (Z'.reverse++3::raw x::L) (3::R)) := by
    apply scan_right
    intro a ha L R
    have hz : a=0 := by exact (List.mem_replicate.mp ha).2
    subst a
    simp [state,TM1.step,M,TM1.stepAux,jump,move]
  have h5 : exec (TM1.step (M get)) 1 (state 4 (w,some x) (Z'.reverse++3::raw x::L) (3::R))=
      some (invariant (gap+b-1) (out++[x]) R (w,some x)) := by
    simp [state,invariant,exec,TM1.step,M,TM1.stepAux,jump,move,Z',L,
      List.reverse_append,List.append_assoc]
  have h1' : exec (TM1.step (M get)) 1 (invariant gap out (block w++R) v)=
      some (state 2 (w,some x) (Z++3::L) (3::R)) := by
    simpa only [Z,L,List.cons_append,List.append_assoc] using h1
  have he := exec_trans (exec_trans (exec_trans (exec_trans h1' h2) h3) h4) h5
  have ht : 2*(gap+b)+3=1+(gap+b+1)+1+Z'.length+1 := by
    simp only [Z',List.length_replicate]
    omega
  rw [ht]
  exact he

lemma consume_none {b} (get : Word b → Option Bool) (w : Word b)
    (hx : get w=none) (gap : ℕ) (out : List Bool) (v : V b) :
    exec (TM1.step (M get)) 1 (invariant gap out (block w) v)=
      some (state 5 (w,none) (List.replicate (gap+b+1) 0++3::out.reverse.map raw++[3]) []) := by
  rcases v with ⟨va,vo⟩
  have he : block w=block w++[] := by simp
  rw [he]
  simp only [exec,TM1.step,invariant,state,M,TM1.stepAux,write₂,List.tail_cons,right₂,
    block,readBlock_spec,fill_all,List.length_finRange,hx,Option.isSome_none,Bool.cond_false,
    jump,Option.bind_some]
  simp only [List.replicate_add,List.replicate_succ,List.append_assoc,
    List.cons_append,zeros_cons]
  congr 3
  simp only [←List.append_assoc,←List.replicate_add,Nat.add_comm]

lemma clear_blanks (l r : ℕ) (w : List A) :
    Tape.mk₂ (List.replicate l (0:A)) (w++List.replicate r 0)=Tape.mk₁ w := by
  have hl : ListBlank.mk (List.replicate l (0:A))=ListBlank.mk ([] : List A) := by
    apply Quotient.sound
    exact Or.inr ⟨l,by simp⟩
  have hr : ListBlank.mk (w++List.replicate r (0:A))=ListBlank.mk w := by
    apply Quotient.sound
    exact Or.inr ⟨r,rfl⟩
  simp only [Tape.mk₂,Tape.mk₁,hl,hr]

lemma finish {b} (get : Word b → Option Bool) (w : Word b)
    (hx : get w=none) (gap : ℕ) (out : List Bool) (v : V b) :
    exec (TM1.step (M get)) (gap+b+out.length+6) (invariant gap out (block w) v)=
      some ⟨none,(w,none),Tape.mk₁ (out.map raw)⟩ := by
  let L := out.reverse.map raw
  let Z := List.replicate (gap+b+1) (0:A)
  have h1 := consume_none get w hx gap out v
  have h2 : exec (TM1.step (M get)) (gap+b+2)
      (state 5 (w,none) (Z++3::L++[3]) [])=
      some (state 6 (w,none) (L++[3]) (3::Z)) := by
    simpa [Z,List.append_assoc] using scan_left (M get) 5 6 (w,none) Z (L++[3]) [] rfl (by
      intro a ha
      have ha' : a=0 := (List.mem_replicate.mp ha).2
      subst a
      decide)
  have h3 : exec (TM1.step (M get)) 1 (state 6 (w,none) (L++[3]) (3::Z))=
      some (state 7 (w,none) (L++[3]) (0::Z)) := by
    simp [exec,state,TM1.step,M,TM1.stepAux,jump]
  have h4 : exec (TM1.step (M get)) (out.length+1)
      (state 7 (w,none) (L++[3]) (0::Z))=
      some (state 8 (w,none) [] (3::L.reverse++0::Z)) := by
    simpa [L] using scan_left (M get) 7 8 (w,none) L [] (0::Z) rfl (by
      intro a ha
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      exact raw_ne_three x)
  have h5 : exec (TM1.step (M get)) 1 (state 8 (w,none) [] (3::L.reverse++0::Z))=
      some ⟨none,(w,none),Tape.mk₁ (out.map raw)⟩ := by
    simp only [exec,TM1.step,state,M,TM1.stepAux,write₂,List.cons_append,List.tail_cons,
      right₂,Option.bind_some]
    have he : L.reverse++0::Z=out.map raw++List.replicate (gap+b+2) 0 := by
      simp [L,Z,List.replicate_succ]
    rw [he]
    have hc := clear_blanks 1 (gap+b+2) (out.map raw)
    exact congrArg (fun t => some (TM1.Cfg.mk none (w,none) t)) hc
  have h1' : exec (TM1.step (M get)) 1 (invariant gap out (block w) v)=
      some (state 5 (w,none) (Z++3::L++[3]) []) := h1
  have he := exec_trans (exec_trans (exec_trans (exec_trans h1' h2) h3) h4) h5
  have ht : gap+b+out.length+6=1+(gap+b+2)+1+(out.length+1)+1 := by omega
  rw [ht]
  exact he

lemma decode_stream {b} (hb : 1≤b) (get : Word b → Option Bool)
    (code : Bool → Bool → Word b) (stop : Bool → Word b)
    (hc : ∀ f x,get (code f x)=some x) (hs : ∀ f,get (stop f)=none)
    (xs : List Bool) (f : Bool) (gap : ℕ) (out : List Bool) (v : V b) :
    ∃ u : V b, exec (TM1.step (M get)) (cost b gap out.length xs.length)
      (invariant gap out (stream code stop f xs) v)=
      some ⟨none,u,Tape.mk₁ ((out++xs).map raw)⟩ := by
  induction xs generalizing f gap out v with
  | nil =>
    refine ⟨(stop f,none),?_⟩
    simpa only [stream,List.length_nil,cost,List.append_nil] using finish get (stop f) (hs f) gap out v
  | cons x xs ih =>
    obtain ⟨u,hu⟩ := ih false (gap+b-1) (out++[x]) (code f x,some x)
    refine ⟨u,?_⟩
    have he := exec_trans (emit_one hb get (code f x) x (hc f x) gap out
      (stream code stop false xs) v) hu
    simpa only [stream,List.length_cons,cost,List.length_append,List.length_singleton,List.length_nil,Nat.zero_add,
      List.append_assoc,List.singleton_append] using he

lemma cost_bound (b gap len n : ℕ) :
    cost b gap len n≤(n+1)*(3*(gap+b*(n+1)+len+n+10)) := by
  induction n generalizing gap len with
  | zero => simp only [cost,Nat.zero_add,Nat.add_zero,Nat.mul_one,Nat.one_mul]; omega
  | succ n ih =>
    rw [cost]
    have hi := ih (gap+b-1) (len+1)
    let H := gap+b*(n+1+1)+len+(n+1)+10
    have hH : gap+b-1+b*(n+1)+(len+1)+n+10≤H := by
      dsimp [H]
      simp only [Nat.mul_add,Nat.mul_one]
      omega
    have hh : 2*(gap+b)+3≤3*H := by
      dsimp [H]
      linarith [Nat.zero_le (b*n)]
    calc _ ≤ 2*(gap+b)+3+(n+1)*(3*(gap+b-1+b*(n+1)+(len+1)+n+10)) := Nat.add_le_add_left hi _
         _ ≤ 2*(gap+b)+3+(n+1)*(3*H) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hH)) _
         _ ≤ (n+1+1)*(3*H) := by linarith only [hh]

lemma start {b} (get : Word b → Option Bool) (R : List A) (v : V b) :
    exec (TM1.step (M get)) 1 ⟨some 0,v,Tape.mk₁ R⟩=
      some (invariant 0 [] R v) := by
  change exec (TM1.step (M get)) 1 (state 0 v [] R)=_
  simp [state,invariant,exec,TM1.step,M,TM1.stepAux,jump,move]

/-- Literal block input to literal digit output; both head position and blank
outside the output are guaranteed, with quadratic bit-time. -/
theorem prepare {b} (hb : 1≤b) (get : Word b → Option Bool)
    (code : Bool → Bool → Word b) (stop : Bool → Word b)
    (hc : ∀ f x,get (code f x)=some x) (hs : ∀ f,get (stop f)=none)
    (xs : List Bool) :
    ∃ t≤(3*b+34)*(xs.length+1)^2, ∃ u : V b,
      exec (TM1.step (M get)) t (TM1.init (stream code stop true xs))=
        some ⟨none,u,Tape.mk₁ (xs.map raw)⟩ := by
  obtain ⟨u,hu⟩ := decode_stream hb get code stop hc hs xs true 0 [] default
  refine ⟨1+cost b 0 0 xs.length,?_,u,?_⟩
  · have hh := cost_bound b 0 0 xs.length
    simp only [Nat.zero_add,Nat.add_zero] at hh
    nlinarith [Nat.zero_le (b*(xs.length+1)^2)]
  · exact exec_trans (start get _ default) hu

/-- A genuine Fin4 finite TM0 output transducer; the encoding/decoding functions
are fixed finite tables and no unbounded state or oracle is used. -/
theorem finite_output {b} (hb : 1≤b) (get : Word b → Option Bool)
    (code : Bool → Bool → Word b) (stop : Bool → Word b)
    (hc : ∀ f x,get (code f x)=some x) (hs : ∀ f,get (stop f)=none) :
    ∃ (m : ℕ) (G : TM0.Machine A (Fin (m+1))) (C : ℕ), 0<C ∧
      ∀ xs : List Bool, ∃ t≤C*(xs.length+1)^2, ∃ a,
        exec (TM0.step G) t (TM0.init (stream code stop true xs))=some a ∧
        TM0.step G a=none ∧ a.Tape=Tape.mk₁ (xs.map raw) := by
  obtain ⟨m,G,D,hD,hG⟩ := OneToZero.finite_compiler (M get)
  refine ⟨m,G,D*(3*b+34),by positivity,?_⟩
  intro xs
  obtain ⟨t,ht,u,hu⟩ := prepare hb get code stop hc hs xs
  obtain ⟨v,hv,a,ha,hh,he⟩ := hG _ t _ hu rfl
  refine ⟨v,hv.trans ?_,a,ha,hh,he⟩
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left D ht

end RationalHitting.TMTime.OutputAdapter

namespace RationalHitting.TMTime.StackTape
open Turing

/-- At the boundary of a stack macrostep, the simulator's tape is determined
by the actual stack contents. There is no junk-cell assumption. -/
lemma unique {K Λ σ : Type*} {Γ : K → Type*}
    {a b : TM2.Cfg Γ Λ σ} {c d : TM1.Cfg (TM2to1.Γ' K Γ) (TM2to1.Λ' K Γ Λ σ) σ}
    (h : TM2to1.TrCfg a c) (h' : TM2to1.TrCfg b d) (hs : a.stk=b.stk) : c.Tape=d.Tape := by
  cases h with
  | mk L hL =>
    cases h' with
    | mk L' hL' =>
      have he : L=L' := by
        apply ListBlank.ext
        intro i
        funext k
        have hh := (hL k).trans ((congrArg (fun S => ListBlank.mk ((S k).map some).reverse) hs).trans (hL' k).symm)
        have hh' := congrArg (fun T => T.nth i) hh
        simpa only [ListBlank.nth_map,proj,PointedMap.mk_val] using hh'
      rw [he]

lemma clean {K Λ σ : Type*} [DecidableEq K] [Inhabited Λ] [Inhabited σ]
    (k : K) (w : List Bool)
    {c : TM1.Cfg (TM2to1.Γ' K (fun _ => Bool)) (TM2to1.Λ' K (fun _ => Bool) Λ σ) σ}
    (h : TM2to1.TrCfg
      (⟨none,default,Function.update (fun _ => []) k w⟩ : TM2.Cfg (fun _ : K => Bool) Λ σ) c) :
    c.Tape=Tape.mk₁ (TM2to1.trInit k w) := by
  exact unique h (TM2to1.trCfg_init (Γ:=fun _ => Bool) (Λ:=Λ) (σ:=σ) k w) rfl

end RationalHitting.TMTime.StackTape

namespace RationalHitting.TMTime.OutputAdapter
open Turing

lemma blockVector {b} (v : List.Vector Bool b) :
    block v.get=v.toList.map bit := by
  have he : List.ofFn v.get=v.toList := by
    rw [←List.Vector.toList_ofFn,List.Vector.ofFn_get]
  rw [block,←List.ofFn_eq_map]
  change List.ofFn (bit ∘ v.get)=_
  rw [←List.map_ofFn,he]

variable {K : Type} [DecidableEq K]

lemma getter_code {b} (k : K) (enc : StackAlphabet K → List.Vector Bool b)
    (dec : List.Vector Bool b → StackAlphabet K) (hd : ∀ a,dec (enc a)=a) (f x : Bool) :
    getter k dec (code k enc f x)=some x := by
  unfold getter code
  rw [List.Vector.ofFn_get]
  exact (congrArg (fun a : StackAlphabet K => a.2 k) (hd (f,Function.update (fun _ => none) k (some x)))).trans (Function.update_self k (some x) (fun _ => none))

lemma getter_stop {K : Type} [DecidableEq K] {b : ℕ} (k : K)
  (enc : RationalHitting.TMTime.OutputAdapter.StackAlphabet K → List.Vector Bool b)
  (dec : List.Vector Bool b → RationalHitting.TMTime.OutputAdapter.StackAlphabet K)
  (hd : ∀ (a : RationalHitting.TMTime.OutputAdapter.StackAlphabet K), dec (enc a) = a)
  (f : Bool) :
  RationalHitting.TMTime.OutputAdapter.getter k dec
      (RationalHitting.TMTime.OutputAdapter.stop enc f) =
    none := by
  unfold getter stop
  rw [List.Vector.ofFn_get]
  exact congrArg (fun a : StackAlphabet K => a.2 k) (hd (f,fun _ => none))

lemma stream_false {b} (k : K) (enc : StackAlphabet K → List.Vector Bool b) (xs : List Bool) :
    stream (code k enc) (stop enc) false xs=
      (xs.flatMap (fun x => (enc (false,Function.update (fun _ => none) k (some x))).toList)).map bit ++
      block (stop enc false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [stream,code,blockVector,List.flatMap_cons,List.map_append,List.append_assoc,ih]

lemma stream_encoding {b} (k : K) (enc : StackAlphabet K → List.Vector Bool b)
    (h0 : enc default=List.Vector.replicate b false) (xs : List Bool) :
    Tape.mk₁ (stream (code k enc) (stop enc) true xs)=
      Tape.mk₁ (((TM2to1.trInit k xs.reverse).flatMap (fun z => (enc z).toList)).map bit) := by
  cases xs with
  | nil =>
    change Tape.mk₁ (block (enc (true,fun _ => none)).get)=_
    rw [blockVector]
    have he : TM2to1.trInit (Γ:=fun _ : K => Bool) k ([] : List Bool)=[(true,fun _ => none)] := rfl
    rw [List.reverse_nil,he]
    change Tape.mk₁ ((enc (true,fun _ => none)).toList.map bit)=
      Tape.mk₁ (((enc (true,fun _ => none)).toList++[]).map bit)
    rw [List.append_nil]
  | cons x xs =>
    have he := InputAdapter.stack_encoding k b enc (x::xs).reverse (by simp)
    simp only [List.reverse_reverse] at he
    have ht : stream (code k enc) (stop enc) true (x::xs)=
        (InputAdapter.emit (fun f x => (enc (f,Function.update (fun _ => none) k (some x))).toList)
          true (x::xs)).map bit ++ List.replicate b 0 := by
      rw [stream,stream_false]
      simp only [code,blockVector,InputAdapter.emit,InputAdapter.emit_false,List.map_append,List.append_assoc]
      have hh : block (stop enc false)=List.replicate b 0 := by
        change block (enc default).get=_
        rw [blockVector,h0]
        change (List.replicate b false).map bit=List.replicate b 0
        exact List.map_replicate
      rw [hh]
    rw [ht,he]
    exact clear_blanks 0 b _

lemma width_pos {K : Type} [DecidableEq K] {b : ℕ}
  (enc : RationalHitting.TMTime.OutputAdapter.StackAlphabet K → List.Vector Bool b)
  (dec : List.Vector Bool b → RationalHitting.TMTime.OutputAdapter.StackAlphabet K)
  (hd : ∀ (a : RationalHitting.TMTime.OutputAdapter.StackAlphabet K), dec (enc a) = a) : 1 ≤ b := by
  by_contra hb
  have hb' : b=0 := by omega
  subst b
  have hh : enc default=enc (true,fun _ => none) := Subsingleton.elim _ _
  have he : (default : StackAlphabet K)=(true,fun _ => none) :=
    (hd _).symm.trans ((congrArg dec hh).trans (hd _))
  have hf := congrArg Prod.fst he
  exact Bool.false_ne_true hf

/-- Exact inverse interface for a clean output stack, including the bottom
marker, right-side blank padding and output order. -/
theorem raw_stack_output {b} (k : K) (enc : StackAlphabet K → List.Vector Bool b)
    (dec : List.Vector Bool b → StackAlphabet K) (h0 : enc default=List.Vector.replicate b false)
    (hd : ∀ a,dec (enc a)=a) :
    ∃ (m : ℕ) (G : TM0.Machine A (Fin (m+1))) (C : ℕ), 0<C ∧
      ∀ xs : List Bool, ∃ t≤C*(xs.length+1)^2, ∃ a,
        exec (TM0.step G) t (TM0.init
          (((TM2to1.trInit k xs.reverse).flatMap (fun z => (enc z).toList)).map bit))=some a ∧
        TM0.step G a=none ∧ a.Tape=Tape.mk₁ (xs.map raw) := by
  obtain ⟨m,G,C,hC,hG⟩ := finite_output (width_pos enc dec hd) (getter k dec) (code k enc) (stop enc)
    (getter_code k enc dec hd) (getter_stop k enc dec hd)
  refine ⟨m,G,C,hC,?_⟩
  intro xs
  obtain ⟨t,ht,a,ha,hh,he⟩ := hG xs
  refine ⟨t,ht,a,?_,hh,he⟩
  have hi : TM0.init (stream (code k enc) (stop enc) true xs)=
      (TM0.init (((TM2to1.trInit k xs.reverse).flatMap (fun z => (enc z).toList)).map bit) : TM0.Cfg A (Fin (m+1))) := by
    exact congrArg (TM0.Cfg.mk default) (stream_encoding k enc h0 xs)
  rwa [hi] at ha

end RationalHitting.TMTime.OutputAdapter

/-! Literal tape-preserving linkage for the raw-input/stack/output compiler.
There is no implicit recoding between machines. -/

end OAI
end

section
-- module Solutions.OAIQW_RationalHitting.Compiler
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.TMTime.Link
open Turing
variable {Γ Λ Δ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited Δ]

attribute [local instance] OAI.RationalHitting.TMTime.Link.sumInhabited
lemma step_left (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ)
    {a b : TM0.Cfg Γ Λ} (h : TM0.step F a=some b) :
    TM0.step (machine F G) (left a)=some (left b) := by
  rcases a with ⟨q,T⟩
  simp only [TM0.step] at h
  cases he : F q T.head with
  | none => simp [he] at h
  | some qr =>
    rcases qr with ⟨r,s⟩
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst b
    cases s <;> simp [TM0.step,machine,left,he]

lemma switch (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ)
    {a : TM0.Cfg Γ Λ} (h : TM0.step F a=none) :
    TM0.step (machine F G) (left a)=some (right (⟨default,a.Tape⟩ : TM0.Cfg Γ Δ)) := by
  have he : F a.q a.Tape.head=none := Option.map_eq_none_iff.mp h
  simp [TM0.step,machine,left,right,he]

lemma step_right (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ) (a : TM0.Cfg Γ Δ) :
    TM0.step (machine F G) (right a)=(TM0.step G a).map right := by
  rcases a with ⟨q,T⟩
  simp only [TM0.step,machine,right,Option.map_map]
  congr 1

lemma run_left (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ)
    (t : ℕ) {a b : TM0.Cfg Γ Λ} (h : exec (TM0.step F) t a=some b) :
    exec (TM0.step (machine F G)) t (left a)=some (left b) := by
  induction t generalizing a with
  | zero => simpa only [exec_zero,Option.some.injEq] using congrArg (fun x => left (Δ:=Δ) x) (Option.some.inj h)
  | succ t ih =>
    obtain ⟨c,hc,hr⟩ := Option.bind_eq_some_iff.mp h
    simp only [exec,step_left F G hc,Option.bind_some]
    exact ih hr

lemma run_right (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ)
    (t : ℕ) (a : TM0.Cfg Γ Δ) :
    exec (TM0.step (machine F G)) t (right a)=(exec (TM0.step G) t a).map right := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    simp only [exec,step_right]
    cases TM0.step G a <;> simp [ih]

/-- Splice two halting finite transducers with exactly one glue step. The
intermediate output is the literal tape required by the second input. -/
theorem finite_sequence [Fintype Λ] [Fintype Δ]
    (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ) :
    ∃ (m : ℕ) (H : TM0.Machine Γ (Fin (m+1))),
      ∀ (w v : List Γ) (t u : ℕ) (a : TM0.Cfg Γ Λ) (b : TM0.Cfg Γ Δ),
        exec (TM0.step F) t (TM0.init w)=some a → TM0.step F a=none →
        a.Tape=Tape.mk₁ v → exec (TM0.step G) u (TM0.init v)=some b → TM0.step G b=none →
        ∃ c, exec (TM0.step H) (t+1+u) (TM0.init w)=some c ∧ TM0.step H c=none ∧ c.Tape=b.Tape := by
  classical
  let S : Finset (Sum Λ Δ) := Finset.univ
  have hs : TM0.Supports (machine F G) (S : Set (Sum Λ Δ)) := by
    constructor
    · simp [S]
    · intro q hq a r s hr
      simp [S]
  obtain ⟨m,H,hH⟩ := FiniteStates.finite_machine (machine F G) S hs
  refine ⟨m,H,?_⟩
  intro w v t u a b ha hh ht hb hh'
  have h1 : exec (TM0.step (machine F G)) t (TM0.init w)=some (left a) := run_left F G t ha
  have h2 : exec (TM0.step (machine F G)) 1 (left a)=some (right (TM0.init v)) := by
    simp only [exec,switch F G hh,Option.bind_some,TM0.init,ht]
  have h3 : exec (TM0.step (machine F G)) u (right (TM0.init v))=some (right b) := by
    rw [run_right,hb,Option.map_some]
  have hr := exec_trans (exec_trans h1 h2) h3
  exact hH w (t+1+u) (right b) hr (by rw [step_right,hh',Option.map_none])

end RationalHitting.TMTime.Link

namespace RationalHitting.TMTime.BinaryLift
open Turing
variable {Λ : Type*} [Inhabited Λ]
lemma run (F : TM0.Machine Bool Λ) (t : ℕ) (a : TM0.Cfg Bool Λ) :
    exec (TM0.step (machine F)) t (cfg a)=(exec (TM0.step F) t a).map cfg := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    simp only [exec,step]
    cases TM0.step F a <;> simp [ih]

lemma run_init (F : TM0.Machine Bool Λ) (w : List Bool) (t : ℕ) (a : TM0.Cfg Bool Λ)
    (hr : exec (TM0.step F) t (TM0.init w)=some a) (hh : TM0.step F a=none) :
    exec (TM0.step (machine F)) t (TM0.init (w.map bit))=some (cfg a) ∧
      TM0.step (machine F) (cfg a)=none := by
  have hi : cfg (Λ:=Λ) (TM0.init w)=TM0.init (w.map bit) := by
    simp only [cfg,TM0.init,Tape.map_mk₁,bitMap]
  constructor
  · rw [←hi,run,hr,Option.map_some]
  · rw [step,hh,Option.map_none]
end RationalHitting.TMTime.BinaryLift

namespace RationalHitting.TMTime.Alphabet
open Turing
lemma tape_init {Γ : Type*} [Inhabited Γ] {b : ℕ}
    (enc : Γ → List.Vector Bool b) (h0 : enc default=List.Vector.replicate b false) (w : List Γ) :
    TM1to1.trTape h0 (Tape.mk₁ w)=Tape.mk₁ (w.flatMap (fun a => (enc a).toList)) := by
  exact congrArg TM1.Cfg.Tape (compiled_init (Λ:=Unit) (σ:=Unit) enc h0 w)
end RationalHitting.TMTime.Alphabet

namespace RationalHitting.StackLanguage.Compiler
open Turing RationalHitting.TMTime
variable {K : Type} [DecidableEq K] [Fintype K]

/-- End-to-end, finite-state, Fin4 one-tape compilation. Input and output are
literal 1/2 digit strings, NOT different encodings hidden by an interface. The
stack program is a single fixed finite syntax tree. Final scratch must be empty;
the designated output stack has reversed output order, as explicitly stated. -/
theorem raw_compilation (p : Program K) (ki ko : K) :
    ∃ (m : ℕ) (G : TM0.Machine (Fin 4) (Fin (m+1))) (C : ℕ), 0<C ∧
      ∀ (w xs : List Bool) (t : ℕ), w≠[] →
        Eval p (Function.update (fun _ => []) ki w)
          (Function.update (fun _ => []) ko xs.reverse) t →
        ∃ u≤C*(w.length+t+xs.length+3)^2, ∃ a,
          exec (TM0.step G) u (TM0.init (w.map InputAdapter.raw))=some a ∧
          TM0.step G a=none ∧ a.Tape=Tape.mk₁ (xs.map OutputAdapter.raw) := by
  classical
  obtain ⟨b,enc,dec,h0,hd,m₁,F,B,hB,hF⟩ := binary_compilation p
  obtain ⟨m₀,I,A,hA,hI⟩ := InputAdapter.raw_stack_input ki b enc
  obtain ⟨m₂,O,D,hD,hO⟩ := OutputAdapter.raw_stack_output ko enc dec h0 hd
  obtain ⟨m₃,J,hJ⟩ := Link.finite_sequence I (BinaryLift.machine F)
  obtain ⟨m₄,H,hH⟩ := Link.finite_sequence J O
  refine ⟨m₄,H,A+B+D+2,by omega,?_⟩
  intro w xs t hw he
  obtain ⟨i,hi,a,ha,hha,hta⟩ := hI w hw
  obtain ⟨j,hj,c,hc,hhc,e,htr,htc⟩ := hF ki w (Function.update (fun _ => []) ko xs.reverse) t he
  obtain ⟨hlift,hhlift⟩ := BinaryLift.run_init F _ j c hc hhc
  have hcle : c.Tape=Tape.mk₁ ((TM2to1.trInit ko xs.reverse).flatMap (fun z => (enc z).toList)) := by
    rw [htc,StackTape.clean ko xs.reverse htr,Alphabet.tape_init]
  have hcl : (BinaryLift.cfg c).Tape=Tape.mk₁
      (((TM2to1.trInit ko xs.reverse).flatMap (fun z => (enc z).toList)).map InputAdapter.bit) := by
    simp only [BinaryLift.cfg,hcle,Tape.map_mk₁]
    rfl
  obtain ⟨a₃,ha₃,hh₃,ht₃⟩ := hJ (w.map InputAdapter.raw)
    (((TM2to1.trInit ki w).flatMap (fun z => (enc z).toList)).map InputAdapter.bit)
    i j a (BinaryLift.cfg c) ha hha hta (by rw [show InputAdapter.bit = BinaryLift.bit from rfl]; exact hlift) hhlift
  have hxt : a₃.Tape=Tape.mk₁
      (((TM2to1.trInit ko xs.reverse).flatMap (fun z => (enc z).toList)).map InputAdapter.bit) := ht₃.trans hcl
  obtain ⟨k,hk,a₂,ha₂,hh₂,ht₂⟩ := hO xs
  obtain ⟨a₄,ha₄,hh₄,ht₄⟩ := hH (w.map InputAdapter.raw)
    (((TM2to1.trInit ko xs.reverse).flatMap (fun z => (enc z).toList)).map InputAdapter.bit)
    (i+1+j) k a₃ a₂ ha₃ hh₃ hxt ha₂ hh₂
  refine ⟨i+1+j+1+k,?_,a₄,ha₄,hh₄,ht₄.trans ht₂⟩
  let R := w.length+t+xs.length+3
  have hi' : i≤A*R^2 := hi.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega : w.length+1≤R) 2))
  have hj' : j≤B*R^2 := hj.trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by omega : w.length+t+3≤R) 2))
  have hk' : k≤D*R^2 := hk.trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left (by omega : xs.length+1≤R) 2))
  have hR : 1≤R^2 := one_le_pow₀ (by dsimp [R]; omega)
  change i+1+j+1+k≤(A+B+D+2)*R^2
  linarith only [hi',hj',hk',hR]

end RationalHitting.StackLanguage.Compiler

end OAI
end

-- ===== from Solutions/Sol_EXA.lean

section
-- module Solutions.OAIQW_RationalHitting.Procedures
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI


namespace RationalHitting

namespace TimeBound

/-- These certificates imply an ordinary fixed positive-coefficient, positive-
degree power bound. This prevents any hidden superpolynomial time allowance. -/
theorem growth (p : TimeBound) :
    ∃ C k : ℕ, 0<C ∧ 0<k ∧ ∀ n : ℕ, 1≤n → p.eval n≤C*n^k := by
  induction p with
  | const c =>
    refine ⟨c+1,1,by omega,by omega,?_⟩
    intro n hn
    simp only [eval,pow_one]
    nlinarith only [hn]
  | «variable» => exact ⟨1,1,by omega,by omega,by intro n _; simp [eval]⟩
  | add p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C+D,k+l,by omega,by omega,?_⟩
    intro n hn
    have hp' := (hp n hn).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right hn (Nat.le_add_right k l)))
    have hq' := (hq n hn).trans (Nat.mul_le_mul_left D
      (Nat.pow_le_pow_right hn (Nat.le_add_left l k)))
    simpa only [eval,Nat.add_mul] using Nat.add_le_add hp' hq'
  | mul p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C*D,k+l,Nat.mul_pos hC hD,by omega,?_⟩
    intro n hn
    calc p.eval n*q.eval n ≤ (C*n^k)*(D*n^l) := Nat.mul_le_mul (hp n hn) (hq n hn)
         _ = (C*D)*n^(k+l) := by rw [pow_add]; ac_rfl

end TimeBound
end RationalHitting


/-! Compositional finite-stack implementation. All the constants introduced
here describe actual finite programs, not arithmetic-operation oracles. -/
namespace RationalHitting.StackLanguage
open Function

attribute [instance] Procedure.finite Procedure.decEq

end RationalHitting.StackLanguage

end OAI
end

section
-- module Solutions.OAIQW_RationalHitting.Feasibility
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function
namespace Feasible
variable {A B C D : Type} {ca : A → List Bool} {cb : B → List Bool}
  {cc : C → List Bool} {cd : D → List Bool} {f : A → B} {g : B → C}

theorem id (ca : A → List Bool) : Feasible ca ca _root_.id := ⟨Procedure.identity ca⟩
theorem const (ca : A → List Bool) (cb : B → List Bool) (b : B) :
    Feasible ca cb (fun _ => b) := ⟨Procedure.const ca cb b⟩
theorem comp (hg : Feasible cb cc g) (hf : Feasible ca cb f) : Feasible ca cc (g ∘ f) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨q.comp p⟩
theorem pair {f : A → B} {g : A → C} (hf : Feasible ca cb f) (hg : Feasible ca cc g) :
    Feasible ca (pairCode cb cc) (fun a => (f a,g a)) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨p.pair q⟩
theorem recode {A' B' : Type} (hf : Feasible ca cb f) (ca' : A' → List Bool)
    (cb' : B' → List Bool) (f' : A' → B') (e : A' → A)
    (hi : ∀ a,ca (e a)=ca' a) (ho : ∀ a,cb (f (e a))=cb' (f' a)) : Feasible ca' cb' f' := by
  obtain ⟨p⟩ := hf; exact ⟨p.recode ca' cb' f' e hi ho⟩
theorem of_eq {g : A → B} (hf : Feasible ca cb f) (h : ∀ a,f a=g a) : Feasible ca cb g := by
  have : f=g := funext h
  simpa only [this] using hf

theorem branch {f g : A → B} (hf : Feasible ca cb f) (hg : Feasible ca cb g) :
    Feasible (pairCode boolCode ca) cb (fun a => if a.1 then f a.2 else g a.2) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨p.branch q⟩
theorem cond {c : A → Bool} {f g : A → B} (hc : Feasible ca boolCode c)
    (hf : Feasible ca cb f) (hg : Feasible ca cb g) :
    Feasible ca cb (fun a => if c a then f a else g a) :=
  (hf.branch hg).comp (hc.pair (id ca))

theorem iterate {f : A → A} (hf : Feasible ca ca f) (Q : TimeBound)
    (hQ : ∀ (n : ℕ) (a : A) (i : ℕ), i≤n →
      (ca (f^[i] a)).length≤Q.eval ((pairCode unaryCode ca (n,a)).length+1)) :
    Feasible (pairCode unaryCode ca) ca (fun a => f^[a.1] a.2) := by
  obtain ⟨p⟩ := hf; exact ⟨p.iterate Q hQ⟩

theorem appendWord : Feasible (pairCode _root_.id _root_.id) _root_.id
    (fun a : List Bool×List Bool => a.1++a.2) := ⟨Procedure.appendWord⟩
theorem reverseWord : Feasible _root_.id _root_.id (List.reverse : List Bool → List Bool) :=
  ⟨Procedure.reverseWord⟩

end Feasible
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

namespace Feasible

theorem binaryAdd : Feasible (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1+a.2) :=
  ⟨Procedure.binaryAdd⟩
theorem binaryMul : Feasible (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1*a.2) :=
  ⟨Procedure.binaryMul⟩

theorem unaryAdd : Feasible (pairCode unaryCode unaryCode) unaryCode (fun a => a.1+a.2) := by
  exact appendWord.recode _ _ _ (fun a => (unaryCode a.1,unaryCode a.2))
    (by intro a; rfl) (by intro a; simp only [unaryCode,id_eq,List.replicate_append_replicate])

end Feasible
end RationalHitting.StackLanguage

end OAI
end

section
-- module Solutions.OAIQW_RationalHitting.Tabulation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool}

theorem listCons (ca : A → List Bool) :
    Feasible (pairCode ca (listCode ca)) (listCode ca) (fun a => a.1::a.2) :=
  (id (pairCode ca (listCode ca))).recode _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)

theorem listSingleton (ca : A → List Bool) : Feasible ca (listCode ca) (fun a => [a]) :=
  (listCons ca).comp ((id ca).pair (const ca (listCode ca) []))

theorem listAppend (ca : A → List Bool) :
    Feasible (pairCode (listCode ca) (listCode ca)) (listCode ca) (fun a => a.1++a.2) :=
  appendWord.recode _ _ _ (fun a => (listCode ca a.1,listCode ca a.2))
    (by intro a; rfl) (by intro a; exact (listCode_append ca a.1 a.2).symm)

end Feasible
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

namespace Feasible

theorem unarySucc : Feasible unaryCode unaryCode Nat.succ := by
  exact (unaryAdd.comp ((id unaryCode).pair (const unaryCode unaryCode 1))).of_eq
    (by intro n; rfl)

end Feasible

lemma tableStep_iterate_fields {A B : Type} (f : A × ℕ → B) (a : A × (ℕ × List B)) (j : ℕ) :
    ((tableStep f)^[j] a).1 = a.1 ∧ ((tableStep f)^[j] a).2.1 = a.2.1+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply']
    simp [tableStep,ih.1,ih.2,Nat.add_assoc]

lemma tableStep_iterate_size {A B : Type} {ca : A → List Bool} {cb : B → List Bool}
    {f : A × ℕ → B} (p : Procedure (pairCode ca unaryCode) cb f)
    (n : ℕ) (a : A × (ℕ × List B)) (j : ℕ) (hj : j≤n) :
    (tableStateCode ca cb ((tableStep f)^[j] a)).length ≤
      (TimeBound.variable*(2*p.bound+4)).eval
        ((pairCode unaryCode (tableStateCode ca cb) (n,a)).length+1) := by
  let N := (pairCode unaryCode (tableStateCode ca cb) (n,a)).length+1
  let P := p.bound.eval N
  have hN : N = 2*n+2*(ca a.1).length+2*a.2.1+(listCode cb a.2.2).length+4 := by
    dsimp [N]
    simp only [pairCode_length,unaryCode_length,tableStateCode_length]
    omega
  have hb : ∀ j≤n, (tableStateCode ca cb ((tableStep f)^[j] a)).length ≤
      (tableStateCode ca cb a).length+j*(2*P+3) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have ih := ih (by omega)
      have hh := tableStep_iterate_fields f a j
      have hf : (cb (f (((tableStep f)^[j] a).1,((tableStep f)^[j] a).2.1))).length≤P := by
        refine (p.size _).trans (p.bound.monotone ?_)
        simp only [pairCode_length,unaryCode_length,hh.1,hh.2]
        omega
      rw [iterate_succ_apply']
      simp only [tableStateCode_length,tableStep,listCode_append,
        listCode_singleton,List.length_append,codeWord_length] at *
      linarith only [ih,hf]
  have hb' := hb j hj
  have hbase : (tableStateCode ca cb a).length≤N := by
    rw [tableStateCode_length,hN]; omega
  have hjN : j≤N := by omega
  change _ ≤ N*(2*P+4)
  linarith only [hb',hbase,Nat.mul_le_mul_right (2*P+3) hjN]

lemma tableStep_iterate_start {A B : Type} (f : A × ℕ → B) (a : A) (n : ℕ) :
    (tableStep f)^[n] (a,0,[]) = (a,n,(List.range n).map (fun i => f (a,i))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    simp [tableStep,List.range_succ]

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A × ℕ → B}

theorem tableStep (hf : Feasible (pairCode ca unaryCode) cb f) :
    Feasible (tableStateCode ca cb) (tableStateCode ca cb) (StackLanguage.tableStep f) := by
  have ha := fst ca (pairCode unaryCode (listCode cb))
  have hr := snd ca (pairCode unaryCode (listCode cb))
  have hi := (fst unaryCode (listCode cb)).comp hr
  have hl := (snd unaryCode (listCode cb)).comp hr
  have hv := hf.comp (ha.pair hi)
  exact (ha.pair ((unarySucc.comp hi).pair
    ((listAppend cb).comp (hl.pair ((listSingleton cb).comp hv))))).of_eq (by intro a; rfl)

/-- Polynomial-time tabulation of an arbitrary polynomial-time callback.
The construction uses only one finite stack program, including all indexing,
record layout, and loop control; the counter is unary. -/
theorem tabulate (hf : Feasible (pairCode ca unaryCode) cb f) :
    Feasible (pairCode unaryCode ca) (listCode cb)
      (fun a => (List.range a.1).map (fun i => f (a.2,i))) := by
  obtain ⟨p⟩ := hf
  have ht := tableStep (show Feasible (pairCode ca unaryCode) cb f from ⟨p⟩)
  have hi := ht.iterate (TimeBound.variable*(2*p.bound+4)) (tableStep_iterate_size p)
  have ha := snd unaryCode ca
  have hn := fst unaryCode ca
  have hinit := ha.pair ((const (pairCode unaryCode ca) unaryCode 0).pair
    (const (pairCode unaryCode ca) (listCode cb) []))
  have he := hi.comp (hn.pair hinit)
  have ho := ((snd unaryCode (listCode cb)).comp (snd ca (pairCode unaryCode (listCode cb)))).comp he
  exact ho.of_eq (by intro a; simp only [comp_apply,tableStep_iterate_start])

end Feasible
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage

export Coding (code)

namespace Poly
open Function
variable {A B C D : Type} [Coding A] [Coding B] [Coding C] [Coding D]

@[fun_prop] theorem id : Poly (fun a : A => a) := Feasible.id code
@[fun_prop] theorem const (b : B) : Poly (fun _ : A => b) := Feasible.const code code b
@[fun_prop] theorem comp {f : A → B} {g : B → C} (hg : Poly g) (hf : Poly f) :
    Poly (fun a => g (f a)) := Feasible.comp hg hf
@[fun_prop] theorem pair {f : A → B} {g : A → C} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => (f a,g a)) := Feasible.pair hf hg
@[fun_prop] theorem subtypeVal (P : A → Prop) : Poly (Subtype.val : {a // P a} → A) :=
  (Feasible.id (code : A → List Bool)).recode _ _ _ Subtype.val (by intro a; rfl) (by intro a; rfl)

theorem subtypeMk {f : A → B} {P : B → Prop} (hf : Poly f) (h : ∀ a,P (f a)) :
    Poly (fun a => (⟨f a,h a⟩ : {b // P b})) :=
  hf.recode _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)

theorem of_eq {f g : A → B} (hf : Poly f) (h : ∀ a,f a=g a) : Poly g :=
  Feasible.of_eq hf h

@[fun_prop] theorem cond {c : A → Bool} {f g : A → B} (hc : Poly c)
    (hf : Poly f) (hg : Poly g) : Poly (fun a => if c a then f a else g a) :=
  Feasible.cond hc hf hg

@[fun_prop] theorem natAdd : Poly (fun a : ℕ×ℕ => a.1+a.2) := Feasible.binaryAdd
@[fun_prop] theorem natMul : Poly (fun a : ℕ×ℕ => a.1*a.2) := Feasible.binaryMul

@[fun_prop] theorem unarySucc : Poly (fun a : Unary => Unary.mk (a.val+1)) :=
  Feasible.unarySucc.recode _ _ _ Unary.val (by intro a; rfl) (by intro a; rfl)
@[fun_prop] theorem unaryAdd : Poly (fun a : Unary×Unary => Unary.mk (a.1.val+a.2.val)) :=
  Feasible.unaryAdd.recode _ _ _ (fun a => (a.1.val,a.2.val)) (by intro a; rfl) (by intro a; rfl)

@[fun_prop] theorem listCons : Poly (fun a : A×List A => a.1::a.2) := Feasible.listCons code
@[fun_prop] theorem listSingleton : Poly (fun a : A => [a]) := Feasible.listSingleton code
@[fun_prop] theorem listAppend : Poly (fun a : List A×List A => a.1++a.2) := Feasible.listAppend code
@[fun_prop] theorem wordAppend : Poly (fun a : BitWord×BitWord => BitWord.mk (a.1.val++a.2.val)) :=
  Feasible.appendWord.recode _ _ _ (fun a => (a.1.val,a.2.val)) (by intro a; rfl) (by intro a; rfl)

theorem tabulate {f : A×Unary → B} (hf : Poly f) :
    Poly (fun a : Unary×A => (List.range a.1.val).map (fun i => f (a.2,⟨i⟩))) := by
  have h := hf.recode (pairCode (code : A→List Bool) unaryCode) code
    (fun a : A×ℕ => f (a.1,⟨a.2⟩)) (fun a => (a.1,Unary.mk a.2))
    (by intro a; rfl) (by intro a; rfl)
  exact h.tabulate.recode _ _ _ (fun a => (a.1.val,a.2)) (by intro a; rfl) (by intro a; rfl)

end Poly
end RationalHitting.StackLanguage

end OAI
end

section
-- module Solutions.OAIQW_RationalHitting.ListProcedures
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Feasible
variable {A : Type} (ca : A → List Bool)

theorem listUncons (z : A) : Feasible (listCode ca) (pairCode ca (listCode ca))
    (fun a => (a.headD z,a.tail)) := by
  refine (show Feasible _root_.id _root_.id _ from ⟨Procedure.padEmpty (codeWord (ca z))⟩).recode
    _ _ _ (listCode ca) (by intro a; rfl) ?_
  intro a
  cases a with
  | nil => simp [pairCode]
  | cons b a =>
    have hne : codeWord (ca b)++listCode ca a≠[] := by
      intro h
      have := congrArg List.length h
      simp at this
    simp [pairCode,hne]

theorem listTail (z : A) : Feasible (listCode ca) (listCode ca) List.tail :=
  (snd ca (listCode ca)).comp (listUncons ca z)

theorem listHeadD (z : A) : Feasible (listCode ca) ca (fun a => a.headD z) :=
  (fst ca (listCode ca)).comp (listUncons ca z)

end Feasible

lemma listCode_tail_le {A : Type} (ca : A → List Bool) (a : List A) :
    (listCode ca a.tail).length≤(listCode ca a).length := by
  cases a <;> simp

lemma listCode_iterate_tail_le {A : Type} (ca : A → List Bool) (a : List A) (n : ℕ) :
    (listCode ca (List.tail^[n] a)).length≤(listCode ca a).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (listCode_tail_le ca _).trans ih

namespace Poly
variable {A : Type} [Coding A]

@[fun_prop] theorem listTail [Inhabited A] : Poly (List.tail : List A → List A) :=
  Feasible.listTail code default
@[fun_prop] theorem listHeadD (z : A) : Poly (fun a : List A => a.headD z) :=
  Feasible.listHeadD code z

theorem iterate {f : A → A} (hf : Poly f) (Q : TimeBound)
    (hQ : ∀ (n : ℕ) (a : A) (i : ℕ), i≤n →
      (code (f^[i] a)).length≤Q.eval ((pairCode unaryCode code (n,a)).length+1)) :
    Poly (fun a : Unary×A => f^[a.1.val] a.2) :=
  (Feasible.iterate hf Q hQ).recode _ _ _ (fun a => (a.1.val,a.2))
    (by intro a; rfl) (by intro a; rfl)

theorem listDrop [Inhabited A] : Poly (fun a : Unary×List A => a.2.drop a.1.val) := by
  have hh := (listTail (A:=A)).iterate TimeBound.variable (by
    intro n a i hi
    have h := listCode_iterate_tail_le (code : A → List Bool) a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    change (listCode code (List.tail^[i] a)).length≤_ at ⊢
    change _≤2*n+1+(listCode code a).length+1
    omega)
  refine hh.of_eq ?_
  intro a
  exact List.tail_iterate _ _

theorem listGetD [Inhabited A] (z : A) :
    Poly (fun a : Unary×List A => (a.2.drop a.1.val).headD z) :=
  (listHeadD z).comp listDrop

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

namespace Poly

@[fun_prop] theorem listLength {A : Type} [Coding A] : Poly (fun a : List A => Unary.mk a.length) :=
  (show Feasible (listCode code) unaryCode List.length from ⟨Procedure.listLength code⟩).recode
    _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)

end Poly
end RationalHitting.StackLanguage


end OAI
end

section
-- module Solutions.OAIQW_RationalHitting.SignedArithmetic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Poly

@[fun_prop] theorem natDifference : Poly (fun a : ℕ×ℕ => (a.1:ℤ)-(a.2:ℤ)) := by
  have h := Feasible.pair natLt natDifferenceAbs
  refine h.recode _ _ _ _root_.id (by intro a;rfl) ?_
  intro a
  change pairCode boolCode Nat.bits (decide (a.1<a.2),_) = intCode _
  have hsign : decide (a.1<a.2)=decide ((a.1:ℤ)-(a.2:ℤ)<0) := by
    simp only [sub_neg, Int.ofNat_lt]
  simp only [intCode,hsign, id_eq]

@[fun_prop] theorem intSign : Poly (fun a : ℤ => decide (a<0)) :=
  (Feasible.fst boolCode Nat.bits).recode _ _ _ (fun a : ℤ => (decide (a<0),a.natAbs))
    (by intro a;rfl) (by intro a;rfl)
@[fun_prop] theorem intAbs : Poly (Int.natAbs : ℤ → ℕ) :=
  (Feasible.snd boolCode Nat.bits).recode _ _ _ (fun a : ℤ => (decide (a<0),a.natAbs))
    (by intro a;rfl) (by intro a;rfl)

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage

lemma int_decompose (z : ℤ) : (positivePart z : ℤ)-(negativePart z : ℤ)=z := by
  by_cases h : z<0
  · simp [positivePart,negativePart,h,abs_of_neg h]
  · simp [positivePart,negativePart,h,abs_of_nonneg (by omega : 0≤z)]

namespace Poly

@[fun_prop] theorem positivePart_poly : Poly StackLanguage.positivePart := by
  unfold StackLanguage.positivePart
  fun_prop
@[fun_prop] theorem negativePart_poly : Poly StackLanguage.negativePart := by
  unfold StackLanguage.negativePart
  fun_prop

@[fun_prop] theorem natCastInt : Poly (fun a : ℕ => (a : ℤ)) := by
  have h := natDifference.comp (show Poly (fun a : ℕ => (a,0)) by fun_prop)
  exact h.of_eq (by intro a;simp)
@[fun_prop] theorem intNeg : Poly (fun a : ℤ => -a) := by
  have h := natDifference.comp (show Poly (fun a : ℤ => (negativePart a,positivePart a)) by fun_prop)
  exact h.of_eq (by intro a; have hh := int_decompose a;omega)
@[fun_prop] theorem intAdd : Poly (fun a : ℤ×ℤ => a.1+a.2) := by
  have h := natDifference.comp (show Poly (fun a : ℤ×ℤ =>
      (positivePart a.1+positivePart a.2,negativePart a.1+negativePart a.2)) by fun_prop)
  exact h.of_eq (by intro a;push_cast; have h1 := int_decompose a.1;have h2 := int_decompose a.2;omega)
@[fun_prop] theorem intMul : Poly (fun a : ℤ×ℤ => a.1*a.2) := by
  have h := natDifference.comp (show Poly (fun a : ℤ×ℤ =>
      (positivePart a.1*positivePart a.2+negativePart a.1*negativePart a.2,
      positivePart a.1*negativePart a.2+negativePart a.1*positivePart a.2)) by fun_prop)
  refine h.of_eq ?_
  intro a
  push_cast
  conv_rhs => rw [← int_decompose a.1,← int_decompose a.2]
  ring

@[fun_prop] theorem natZero : Poly (fun a : ℕ => decide (a=0)) := by
  refine (show Feasible _root_.id boolCode _ from ⟨Procedure.wordEmpty⟩).recode
    _ _ _ Nat.bits (by intro a;rfl) ?_
  intro a
  change boolCode a.bits.isEmpty = boolCode (decide (a=0))
  by_cases h : a=0
  · simp [h]
  · have hh : a.bits≠[] := by
      intro e
      have he := congrArg wordValue e
      simp only [wordValue_bits,wordValue] at he
      exact h he
    cases he : a.bits with
    | nil => exact (hh he).elim
    | cons b w => simp [show a≠0 from h]

@[fun_prop] theorem intZero : Poly (fun a : ℤ => decide (a=0)) := by
  have h := natZero.comp intAbs
  exact h.of_eq (by intro a;simp)

@[fun_prop] theorem boolNot : Poly Bool.not := by
  have h : Poly (fun a : Bool => if a then false else true) := by fun_prop
  exact h.of_eq (by intro a;cases a <;> rfl)
@[fun_prop] theorem boolAnd : Poly (fun a : Bool×Bool => a.1 && a.2) := by
  have h : Poly (fun a : Bool×Bool => if a.1 then a.2 else false) := by fun_prop
  exact h.of_eq (by intro a;cases a.1 <;> rfl)

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

lemma succ_iterate (a n : ℕ) : Nat.succ^[n] a=a+n := by
  induction n with
  | zero => simp
  | succ n ih => simp [iterate_succ_apply',ih,Nat.add_assoc]

lemma bits_length_le (n : ℕ) : n.bits.length≤n := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n))

namespace Poly
@[fun_prop] theorem unaryToNat : Poly (Unary.val : Unary → ℕ) := by
  have hs : Poly Nat.succ := by
    exact (natAdd.comp (show Poly (fun a : ℕ => (a,1)) by fun_prop)).of_eq (by intro a;rfl)
  have hh := hs.iterate (2*TimeBound.variable) (by
    intro n a i hi
    simp only [succ_iterate,nat_code_length,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_variable,pairCode_length,unaryCode_length]
    have h := add_bits_length a i
    have h' := bits_length_le i
    omega)
  have ht := hh.comp (show Poly (fun a : Unary => (a,(0:ℕ))) by fun_prop)
  exact ht.of_eq (by intro a;simp [succ_iterate])

@[fun_prop] theorem unaryPred : Poly (fun a : Unary => Unary.mk (a.val-1)) :=
  (show Feasible unaryCode unaryCode Nat.pred from ⟨Procedure.unaryPred⟩).recode
    _ _ _ Unary.val (by intro a;rfl) (by intro a;rfl)

@[fun_prop] theorem unaryZero : Poly (fun a : Unary => decide (a.val=0)) := by
  exact natZero.comp unaryToNat

@[fun_prop] theorem unaryLt : Poly (fun a : Unary×Unary => decide (a.1.val<a.2.val)) := by
  exact natLt.comp (show Poly (fun a : Unary×Unary => (a.1.val,a.2.val)) by fun_prop)

@[fun_prop] theorem unaryLe : Poly (fun a : Unary×Unary => decide (a.1.val≤a.2.val)) := by
  have hh := boolNot.comp (unaryLt.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop))
  exact hh.of_eq (by
    intro a
    by_cases h : a.1.val≤a.2.val
    · simp [h,show ¬a.2.val<a.1.val by omega]
    · simp [h,show a.2.val<a.1.val by omega])

@[fun_prop] theorem unaryEq : Poly (fun a : Unary×Unary => decide (a.1.val=a.2.val)) := by
  have hh := boolAnd.comp (unaryLe.pair
    (unaryLe.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop)))
  exact hh.of_eq (by intro a;by_cases h : a.1.val=a.2.val <;> simp_all;omega)

lemma unaryPred_iterate (a : Unary) (n : ℕ) :
    (fun a : Unary => Unary.mk (a.val-1))^[n] a=Unary.mk (a.val-n) := by
  induction n with
  | zero => cases a;rfl
  | succ n ih => simp [iterate_succ_apply',ih,Nat.sub_sub ]

@[fun_prop] theorem unarySub : Poly (fun a : Unary×Unary => Unary.mk (a.1.val-a.2.val)) := by
  have hh := unaryPred.iterate TimeBound.variable (by
    intro n a i hi
    simp only [unaryPred_iterate,unary_code_length,TimeBound.eval_variable,pairCode_length,
      unaryCode_length]
    omega)
  have ht := hh.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop)
  exact ht.of_eq (by intro a;exact unaryPred_iterate _ _)

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

lemma int_add_bits_le (a b : ℤ) : (a+b).natAbs.bits.length≤a.natAbs.bits.length+b.natAbs.bits.length :=
  (nat_bits_mono (Int.natAbs_add_le a b)).trans (add_bits_length a.natAbs b.natAbs)

lemma int_mul_bits_le (a b : ℤ) : (a*b).natAbs.bits.length≤a.natAbs.bits.length+b.natAbs.bits.length := by
  simpa only [Int.natAbs_mul, wordValue_bits] using product_bits_length a.natAbs.bits b.natAbs.bits

lemma powerStep_iterate (a : ℤ×ℤ) (n : ℕ) :
    (fun a : ℤ×ℤ => (a.1,a.2*a.1))^[n] a=(a.1,a.2*a.1^n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [iterate_succ_apply',ih,pow_succ,mul_assoc]

lemma int_pow_bits_le (a : ℤ) (n : ℕ) : (a^n).natAbs.bits.length≤1+n*a.natAbs.bits.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hh := int_mul_bits_le (a^n) a
    linarith only [ih,hh]

namespace Poly

@[fun_prop] theorem intPow : Poly (fun a : ℤ×Unary => a.1^a.2.val) := by
  have hs : Poly (fun a : ℤ×ℤ => (a.1,a.2*a.1)) := by fun_prop
  have ht := hs.iterate (10*(TimeBound.variable+1)^2) (by
    intro n a i hi
    simp only [powerStep_iterate,prod_code_length,int_code_length,TimeBound.eval_mul,
      TimeBound.eval_numeral,TimeBound.eval_pow,TimeBound.eval_add,TimeBound.eval_variable,
      pairCode_length,unaryCode_length]
    have hh := int_mul_bits_le a.2 (a.1^i)
    have hp := int_pow_bits_le a.1 i
    have hin := Nat.mul_le_mul_right a.1.natAbs.bits.length hi
    nlinarith only [hh,hp,hin,Nat.zero_le (a.1.natAbs.bits.length^2),
      Nat.zero_le (a.2.natAbs.bits.length^2),Nat.zero_le (n^2)])
  have hm := (show Poly (Prod.snd : ℤ×ℤ → ℤ) from snd).comp
    (ht.comp (show Poly (fun a : ℤ×Unary => (a.2,(a.1,(1:ℤ)))) by fun_prop))
  exact hm.of_eq (by intro a;simp [powerStep_iterate])

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

lemma sumStep_code_le (a : List ℤ×ℤ) : (code (sumStep a)).length≤(code a).length := by
  rcases a with ⟨l,z⟩
  cases l with
  | nil => simp [sumStep]
  | cons x l =>
    have hh := int_add_bits_le z x
    simp only [sumStep,List.tail_cons,List.headD_cons,prod_code_length,int_code_length]
    change 2*(listCode code l).length+1+(z+x).natAbs.bits.length+3≤
      2*(listCode code (x::l)).length+1+z.natAbs.bits.length+3
    simp only [listCode_cons,List.length_append,codeWord_length,int_code_length]
    omega

lemma sumStep_code_iterate_le (a : List ℤ×ℤ) (n : ℕ) :
    (code (sumStep^[n] a)).length≤(code a).length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact (sumStep_code_le _).trans ih

lemma sumStep_iterate_length (l : List ℤ) (z : ℤ) :
    sumStep^[l.length] (l,z)=([],z+l.sum) := by
  induction l generalizing z with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,iterate_succ_apply]
    simp only [sumStep,List.tail_cons,List.headD_cons,ih,List.sum_cons]
    simp [add_assoc]

namespace Poly
@[fun_prop] theorem listSum : Poly (List.sum : List ℤ → ℤ) := by
  have hs : Poly sumStep := by unfold sumStep; fun_prop
  have ht := hs.iterate TimeBound.variable (by
    intro n a i hi
    have hh := sumStep_code_iterate_le a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    omega)
  have hm := (show Poly (Prod.snd : List ℤ×ℤ → ℤ) from snd).comp
    (ht.comp (show Poly (fun a : List ℤ => (Unary.mk a.length,(a,(0:ℤ)))) by fun_prop))
  exact hm.of_eq (by intro a;simp [sumStep_iterate_length])

end Poly
end RationalHitting.StackLanguage

end OAI
end
section
-- module Solutions.OAIQW_RationalHitting.UnaryArithmetic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function

lemma unaryMulStep_iterate (a : Unary×Unary) (n : ℕ) :
    (fun a : Unary×Unary => (a.1,Unary.mk (a.2.val+a.1.val)))^[n] a=
      (a.1,Unary.mk (a.2.val+n*a.1.val)) := by
  induction n with
  | zero => cases a; cases ‹Unary› ; simp
  | succ n ih => simp only [iterate_succ_apply',ih];congr 2;simp [Nat.succ_mul,Nat.add_assoc]

namespace Poly
@[fun_prop] theorem unaryMul : Poly (fun a : Unary×Unary => Unary.mk (a.1.val*a.2.val)) := by
  have hs : Poly (fun a : Unary×Unary => (a.1,Unary.mk (a.2.val+a.1.val))) :=
    (show Poly (Prod.fst : Unary×Unary → Unary) from fst).pair
      (unaryAdd.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop))
  have ht := hs.iterate (10*(TimeBound.variable+1)^2) (by
    intro n a i hi
    simp only [unaryMulStep_iterate,prod_code_length,unary_code_length,TimeBound.eval_mul,
      TimeBound.eval_numeral,TimeBound.eval_pow,TimeBound.eval_add,TimeBound.eval_variable,
      pairCode_length,unaryCode_length]
    have hin := Nat.mul_le_mul_right a.1.val hi
    nlinarith only [hin,Nat.zero_le (a.1.val^2),Nat.zero_le (a.2.val^2),Nat.zero_le (n^2)])
  have hm := (show Poly (Prod.snd : Unary×Unary → Unary) from snd).comp
    (ht.comp (show Poly (fun a : Unary×Unary => (a.2,(a.1,(⟨0⟩:Unary)))) by fun_prop))
  exact hm.of_eq (by intro a;simp [unaryMulStep_iterate,Nat.mul_comm])

theorem unaryPow (k : ℕ) : Poly (fun a : Unary => Unary.mk (a.val^k)) := by
  induction k with
  | zero => simpa using (const (A:=Unary) (Unary.mk 1))
  | succ k ih =>
    exact (unaryMul.comp (ih.pair (show Poly (fun a : Unary => a) from id))).of_eq
      (by intro a;simp [pow_succ])

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

lemma divStep_size (a : DivState) : (code (divStep a)).length≤(code a).length+3 := by
  unfold divStep
  split_ifs <;> simp only [prod_code_length,unary_code_length] <;> omega

lemma divStep_iterate_size (a : DivState) (n : ℕ) :
    (code (divStep^[n] a)).length≤(code a).length+3*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    have hh:=divStep_size (divStep^[n] a)
    omega

lemma divStep_expected (d n : ℕ) :
    divStep (⟨d⟩,(⟨n/d⟩,⟨n%d⟩))=(⟨d⟩,(⟨(n+1)/d⟩,⟨(n+1)%d⟩)) := by
  by_cases hd : d=0
  · subst d;simp [divStep]
  have hp : 0<d := by omega
  have hr := Nat.mod_lt n hp
  have he := Nat.div_add_mod n d
  by_cases h : d≤n%d+1
  · have hb : n%d+1=d := by omega
    have hn : n+1=d*(n/d+1) := by linarith only [he,hb]
    have hq : (n+1)/d=n/d+1 := Nat.div_eq_of_eq_mul_right hp hn
    have hm : (n+1)%d=0 := by rw [hn,Nat.mul_mod_right]
    simp [divStep,hp,hq,hm,hb]
  · have hb : n%d+1<d := by omega
    have hq : (n+1)/d=n/d := Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using (show d*(n/d)≤n+1 by omega)) (by linarith only [he,hb])
    have hm : (n+1)%d=n%d+1 := by
      have hh := Nat.div_add_mod (n+1) d
      rw [hq] at hh
      omega
    simp [divStep,h,hq,hm]

lemma divStep_iterate (d : Unary) (n : ℕ) :
    divStep^[n] (d,(⟨0⟩,⟨0⟩))=(d,(⟨n/d.val⟩,⟨n%d.val⟩)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    exact divStep_expected d.val n

namespace Poly
@[fun_prop] theorem divStep_poly : Poly divStep := by
  have hc : Poly (fun a : DivState => decide (0<a.1.val ∧ a.1.val≤a.2.2.val+1)) := by
    have hz := boolNot.comp (unaryZero.comp (show Poly (Prod.fst : DivState → Unary) from fst))
    have hle := unaryLe.comp ((show Poly (Prod.fst : DivState → Unary) from fst).pair
      (unarySucc.comp (show Poly (fun a : DivState => a.2.2) by fun_prop)))
    exact (boolAnd.comp (hz.pair hle)).of_eq (by intro a;simp [Nat.pos_iff_ne_zero])
  have hy : Poly (fun a : DivState => ((⟨a.2.1.val+1⟩:Unary),(⟨a.2.2.val+1-a.1.val⟩:Unary))) :=
    (unarySucc.comp (show Poly (fun a : DivState => a.2.1) by fun_prop)).pair
      (unarySub.comp ((unarySucc.comp (show Poly (fun a : DivState => a.2.2) by fun_prop)).pair
        (show Poly (Prod.fst : DivState → Unary) from fst)))
  have hn : Poly (fun a : DivState => (a.2.1,(⟨a.2.2.val+1⟩:Unary))) :=
    (show Poly (fun a : DivState => a.2.1) by fun_prop).pair
      (unarySucc.comp (show Poly (fun a : DivState => a.2.2) by fun_prop))
  exact ((show Poly (Prod.fst : DivState → Unary) from fst).pair (hc.cond hy hn)).of_eq
    (by intro a;simp [divStep])

@[fun_prop] theorem unaryDivMod : Poly (fun a : Unary×Unary => ((⟨a.1.val/a.2.val⟩:Unary),(⟨a.1.val%a.2.val⟩:Unary))) := by
  have hh := divStep_poly.iterate (4*TimeBound.variable) (by
    intro n a i hi
    have h:=divStep_iterate_size a i
    simp only [TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable,pairCode_length,unaryCode_length]
    omega)
  have ho := (show Poly (Prod.snd : DivState → Unary×Unary) from snd).comp
    (hh.comp (show Poly (fun a : Unary×Unary => (a.1,(a.2,((⟨0⟩:Unary),(⟨0⟩:Unary))))) by fun_prop))
  exact ho.of_eq (by intro a;simp [divStep_iterate])

@[fun_prop] theorem unaryDiv : Poly (fun a : Unary×Unary => Unary.mk (a.1.val/a.2.val)) := fst.comp unaryDivMod
@[fun_prop] theorem unaryMod : Poly (fun a : Unary×Unary => Unary.mk (a.1.val%a.2.val)) := snd.comp unaryDivMod
end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage

namespace Poly
@[fun_prop] theorem bitLength : Poly (fun a : BitWord => Unary.mk a.val.length) :=
  (show Feasible _root_.id unaryCode List.length from ⟨Procedure.wordLength⟩).recode
    _ _ _ BitWord.val (by intro a;rfl) (by intro a;rfl)

@[fun_prop] theorem natBitLength : Poly (fun a : ℕ => Unary.mk a.bits.length) :=
  (show Feasible _root_.id unaryCode List.length from ⟨Procedure.wordLength⟩).recode
    _ _ _ Nat.bits (by intro a;rfl) (by intro a;rfl)

@[fun_prop] theorem natSize : Poly (fun a : ℕ => Unary.mk a.size) :=
  natBitLength.of_eq (fun a => congrArg Unary.mk (Nat.size_eq_bits_len a))
end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

lemma doubleBelow_iterate_bound (t v k : ℕ) : (doubleBelow t)^[k] v≤ max v (2*t) := by
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    rw [iterate_succ_apply']
    change (if (doubleBelow t)^[k] v≤t then (doubleBelow t)^[k] v+(doubleBelow t)^[k] v
      else (doubleBelow t)^[k] v)≤ max v (2*t)
    split_ifs with h
    · exact (show (doubleBelow t)^[k] v+(doubleBelow t)^[k] v≤2*t by omega).trans (le_max_right _ _)
    · exact ih

lemma doubleState_iterate (a : Unary×Unary) (k : ℕ) :
    doubleState^[k] a=(a.1,⟨(doubleBelow a.1.val)^[k] a.2.val⟩) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterate_succ_apply',ih,doubleState]

lemma doubleBelow_iterate_pow (t k : ℕ) (hk : k≤t.size) :
    (doubleBelow t)^[k] 1=2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',ih (by omega)]
    have h : 2^k≤t := by
      by_contra hh
      have hs := Nat.size_le.mpr (show t<2^k by omega)
      omega
    simp [doubleBelow,h,pow_succ,Nat.mul_two]

lemma nat_size_log {t : ℕ} (ht : 0<t) : t.size=Nat.log 2 t+1 := by
  have hle := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1<2) t)
  have hpow := Nat.pow_log_le_self 2 ht.ne'
  have hlo : Nat.log 2 t<t.size := by
    by_contra hh
    have h := Nat.size_le.mp (show t.size≤Nat.log 2 t by omega)
    omega
  omega

namespace Poly
@[fun_prop] theorem doubleState_poly : Poly doubleState := by
  have hc := unaryLe.comp (show Poly (fun a : Unary×Unary => (a.2,a.1)) by fun_prop)
  have hs := unaryAdd.comp (show Poly (fun a : Unary×Unary => (a.2,a.2)) by fun_prop)
  exact ((show Poly (Prod.fst : Unary×Unary → Unary) from fst).pair
    (hc.cond hs (show Poly (Prod.snd : Unary×Unary → Unary) from snd))).of_eq
      (by intro a;simp [doubleState,doubleBelow];split_ifs <;> rfl)

@[fun_prop] theorem unaryNextPower : Poly (fun a : Unary => Unary.mk (2^a.val.size)) := by
  have hh := doubleState_poly.iterate (2*TimeBound.variable) (by
    intro n a i hi
    rw [doubleState_iterate]
    have hb := doubleBelow_iterate_bound a.1.val a.2.val i
    simp only [TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable,
      pairCode_length,unaryCode_length,prod_code_length,unary_code_length]
    omega)
  have hn := natSize.comp unaryToNat
  have hout := (show Poly (Prod.snd : Unary×Unary → Unary) from snd).comp
    (hh.comp (hn.pair (show Poly (fun a : Unary => (a,(⟨1⟩:Unary))) by fun_prop)))
  exact hout.of_eq (by intro a;simp [doubleState_iterate,doubleBelow_iterate_pow])

@[fun_prop] theorem unaryLogTwo : Poly (fun a : Unary => Unary.mk (Nat.log 2 a.val)) := by
  have hh := unaryPred.comp (natSize.comp unaryToNat)
  refine hh.of_eq ?_
  intro a
  by_cases h : a.val=0
  · simp [h]
  · simp [nat_size_log (show 0<a.val by omega)]

end Poly
end RationalHitting.StackLanguage

end OAI
end
section
-- module Solutions.OAIQW_RationalHitting.MatrixComputation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage
open Function
variable {A : Type} [Coding A]

 lemma flattenStep_code_le (a : List (List A)×List A) :
    (code (flattenStep a)).length≤(code a).length := by
  rcases a with ⟨l,r⟩
  cases l with
  | nil => simp [flattenStep]
  | cons x l =>
    simp only [flattenStep,List.tail_cons,List.headD_cons,prod_code_length]
    change 2*(listCode code l).length+1+(listCode code (r++x)).length≤
      2*(listCode code (x::l)).length+1+(listCode code r).length
    simp only [listCode_cons,listCode_append,List.length_append,codeWord_length]
    change _≤2*(2*(listCode code x).length+1+(listCode code l).length)+1+(listCode code r).length
    omega

 lemma flattenStep_iterate_code (a : List (List A)×List A) (k : ℕ) :
    (code (flattenStep^[k] a)).length≤(code a).length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply'];exact (flattenStep_code_le _).trans ih

 lemma flattenStep_iterate {A : Type} [Coding A] (l : List (List A)) (r : List A) :
    flattenStep^[l.length] (l,r)=([],r++l.flatten) := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,iterate_succ_apply]
    simp [flattenStep,ih,List.append_assoc]

namespace Poly
@[fun_prop] theorem listFlatten : Poly (List.flatten : List (List A) → List A) := by
  have hs : Poly (flattenStep (A:=A)) := by
    unfold flattenStep
    fun_prop
  have ht := hs.iterate TimeBound.variable (by
    intro n a i hi
    have hh := flattenStep_iterate_code a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    omega)
  have ho := (show Poly (Prod.snd : List (List A)×List A → List A) from snd).comp
    (ht.comp (show Poly (fun a : List (List A) => (Unary.mk a.length,(a,([] : List A)))) by fun_prop))
  exact ho.of_eq (by intro a;simp [flattenStep_iterate])

end Poly
end RationalHitting.StackLanguage


namespace RationalHitting.StackLanguage
open Function

lemma concatStep_code_le (a : List BitWord×BitWord) :
    (code (concatStep a)).length≤(code a).length := by
  rcases a with ⟨l,⟨r⟩⟩
  cases l with
  | nil => simp [concatStep]
  | cons x l =>
    simp only [concatStep,List.tail_cons,List.headD_cons,prod_code_length]
    change 2*(listCode code l).length+1+(r++x.val).length≤
      2*(listCode code (x::l)).length+1+r.length
    simp only [listCode_cons,List.length_append,codeWord_length]
    change _≤2*(2*x.val.length+1+(listCode code l).length)+1+r.length
    omega

lemma concatStep_iterate_code (a : List BitWord×BitWord) (k : ℕ) :
    (code (concatStep^[k] a)).length≤(code a).length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply'];exact (concatStep_code_le _).trans ih

lemma concatStep_iterate (l : List BitWord) (r : List Bool) :
    concatStep^[l.length] (l,⟨r⟩)=([],⟨r++l.flatMap BitWord.val⟩) := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,iterate_succ_apply]
    simp [concatStep,ih,List.append_assoc]

namespace Poly
@[fun_prop] theorem wordConcat : Poly (fun l : List BitWord => BitWord.mk (l.flatMap BitWord.val)) := by
  have hs : Poly concatStep := by
    have hh : Poly (fun a : List BitWord×BitWord => (a.2,a.1.headD ⟨[]⟩)) := by fun_prop
    exact (listTail.comp fst).pair (wordAppend.comp hh)
  have ht := hs.iterate TimeBound.variable (by
    intro n a i hi
    have hh := concatStep_iterate_code a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    omega)
  have ho := (show Poly (Prod.snd : List BitWord×BitWord → BitWord) from snd).comp
    (ht.comp (show Poly (fun a : List BitWord => (Unary.mk a.length,(a,(⟨[]⟩ : BitWord)))) by fun_prop))
  exact ho.of_eq (by intro a;simp [concatStep_iterate])
end Poly
end RationalHitting.StackLanguage

end OAI
end

section
set_option linter.all false
namespace OAI
namespace RationalHitting.StackLanguage
namespace Poly
variable {A B : Type} [Coding A] [Coding B]

theorem tabulateUp {n : A → ℕ} {f : A×Unary → B}
    (hn : Poly (fun a => Unary.mk (n a))) (hf : Poly f) :
    Poly (fun a => (List.range (n a)).map (fun i => f (a,⟨i⟩))) :=
  hf.tabulate.comp (hn.pair (show Poly (fun a : A => a) from id))

theorem flatMapUp {n : A → ℕ} {f : A×Unary → List B}
    (hn : Poly (fun a => Unary.mk (n a))) (hf : Poly f) :
    Poly (fun a => (List.range (n a)).flatMap (fun i => f (a,⟨i⟩))) :=
  (listFlatten.comp (tabulateUp hn hf)).of_eq (by intro a;rw [List.flatMap_def])

theorem wordRange {n : A → ℕ} {f : A×Unary → BitWord}
    (hn : Poly (fun a => Unary.mk (n a))) (hf : Poly f) :
    Poly (fun a => BitWord.mk ((List.range (n a)).flatMap (fun i => (f (a,⟨i⟩)).val))) :=
  (wordConcat.comp (tabulateUp hn hf)).of_eq (by intro a;simp [List.flatMap_map])
end Poly
end RationalHitting.StackLanguage
end OAI
end


namespace ExplA

open ExplicitTensorBarrier694.Explicit ExplIface
open OAI.RationalHitting
open OAI.RationalHitting.StackLanguage (Unary BitWord Coding)

/-! ## Spec side -/

/-- The entries of `explicitFamily n` as a function of natural-number coordinates. -/
def ef (n a b c : ℕ) : ℤ :=
  if 16 ≤ n then blockEntry (fourthRoot n) (n / (fourthRoot n) ^ 2) a b c else 0

def zeroWord : List Bool := symBits 3 ++ symBits 1 ++ symBits 5

def powWord (r : ℕ) : List Bool :=
  symBits 3 ++ symBits 2 ++ (List.range r).flatMap (fun _ => symBits 1) ++ symBits 5

lemma finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

lemma finRange_flatMap {B : Type} (n : ℕ) (g : ℕ → List B) :
    (List.finRange n).flatMap (fun i => g i.val) = (List.range n).flatMap g := by
  rw [← finRange_map_val, List.flatMap_map]

lemma wordBits_append (u v : List Symbol) : wordBits (u ++ v) = wordBits u ++ wordBits v := by
  simp [wordBits]

lemma wordBits_flatMap {B : Type} (l : List B) (g : B → List Symbol) :
    wordBits (l.flatMap g) = l.flatMap (fun x => wordBits (g x)) := by
  simp [wordBits, List.flatMap_assoc]

lemma outBits_eq (n : ℕ) :
    outBits n = (List.range n).flatMap (fun a => (List.range n).flatMap (fun b =>
      (List.range n).flatMap (fun c => wordBits (integerWord (ef n a b c))))) := by
  unfold outBits tensorWord
  rw [wordBits_flatMap]
  rw [← finRange_flatMap]
  congr 1; funext a
  rw [wordBits_flatMap, ← finRange_flatMap]
  congr 1; funext b
  rw [wordBits_flatMap, ← finRange_flatMap]
  rfl

lemma binary_two_pow (r : ℕ) : binary (2 ^ r) = 2 :: List.replicate r 1 := by
  have h : Nat.digits 2 (2 ^ r) = List.replicate r 0 ++ [1] := by
    have := Nat.digits_base_pow_mul (b := 2) (k := r) (m := 1) (by norm_num) (by norm_num)
    simpa using this
  unfold binary
  rw [if_neg (by positivity), h]
  simp [List.map_replicate]

lemma wordBits_replicate (r : ℕ) (s : Symbol) :
    wordBits (List.replicate r s) = (List.range r).flatMap (fun _ => symBits s) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ', wordBits_append, ih, List.range_succ, List.flatMap_append]
    simp [wordBits]

lemma wordBits_pow (r : ℕ) : wordBits (integerWord ((2 : ℤ) ^ r)) = powWord r := by
  have hn : ¬ ((2 : ℤ) ^ r < 0) := by
    have : (0 : ℤ) < 2 ^ r := by positivity
    omega
  have ha : ((2 : ℤ) ^ r).natAbs = 2 ^ r := by
    rw [Int.natAbs_pow]; rfl
  have he : integerWord ((2 : ℤ) ^ r) = [3] ++ [2] ++ List.replicate r 1 ++ [5] := by
    unfold integerWord
    rw [if_neg hn, ha, binary_two_pow]
    simp
  rw [he, wordBits_append, wordBits_append, wordBits_append, wordBits_replicate]
  simp [wordBits, powWord]

lemma wordBits_zero : wordBits (integerWord 0) = zeroWord := by
  decide

/-- The Boolean support condition of the entry. -/
def cnd (n a b c : ℕ) : Bool :=
  decide (16 ≤ n) &&
    (decide (a < n / fourthRoot n ^ 2 * fourthRoot n ^ 2) &&
    (decide (b < n / fourthRoot n ^ 2 * fourthRoot n ^ 2) &&
    (decide (c < n / fourthRoot n ^ 2 * fourthRoot n ^ 2) &&
    decide (c / fourthRoot n = a / fourthRoot n ^ 2 + b / fourthRoot n))))

def rr (n a b c : ℕ) : ℕ :=
  (a % fourthRoot n ^ 2) * (b / fourthRoot n + b % fourthRoot n + c % fourthRoot n)

lemma entry_eq (n a b c : ℕ) :
    wordBits (integerWord (ef n a b c)) = if cnd n a b c then powWord (rr n a b c) else zeroWord := by
  unfold ef cnd rr blockEntry
  by_cases h16 : 16 ≤ n
  · simp only [h16, if_true, decide_true, Bool.true_and]
    split_ifs with h1 h2 h2
    · exact wordBits_pow _
    · exfalso; apply h2; simp_all
    · exfalso; simp_all
    · exact wordBits_zero
  · simp only [h16, if_false, decide_false, Bool.false_and]
    exact wordBits_zero

/-! ## Poly side -/

variable {A : Type} [Coding A]

lemma umul {f g : A → Unary} (hf : StackLanguage.Poly f) (hg : StackLanguage.Poly g) :
    StackLanguage.Poly (fun x => (⟨(f x).val * (g x).val⟩ : Unary)) := StackLanguage.Poly.unaryMul.comp (hf.pair hg)
lemma uadd {f g : A → Unary} (hf : StackLanguage.Poly f) (hg : StackLanguage.Poly g) :
    StackLanguage.Poly (fun x => (⟨(f x).val + (g x).val⟩ : Unary)) := StackLanguage.Poly.unaryAdd.comp (hf.pair hg)
lemma udiv {f g : A → Unary} (hf : StackLanguage.Poly f) (hg : StackLanguage.Poly g) :
    StackLanguage.Poly (fun x => (⟨(f x).val / (g x).val⟩ : Unary)) := StackLanguage.Poly.unaryDiv.comp (hf.pair hg)
lemma umod {f g : A → Unary} (hf : StackLanguage.Poly f) (hg : StackLanguage.Poly g) :
    StackLanguage.Poly (fun x => (⟨(f x).val % (g x).val⟩ : Unary)) := StackLanguage.Poly.unaryMod.comp (hf.pair hg)
lemma ult {f g : A → Unary} (hf : StackLanguage.Poly f) (hg : StackLanguage.Poly g) :
    StackLanguage.Poly (fun x => decide ((f x).val < (g x).val)) := StackLanguage.Poly.unaryLt.comp (hf.pair hg)
lemma ule {f g : A → Unary} (hf : StackLanguage.Poly f) (hg : StackLanguage.Poly g) :
    StackLanguage.Poly (fun x => decide ((f x).val ≤ (g x).val)) := StackLanguage.Poly.unaryLe.comp (hf.pair hg)
lemma ueq {f g : A → Unary} (hf : StackLanguage.Poly f) (hg : StackLanguage.Poly g) :
    StackLanguage.Poly (fun x => decide ((f x).val = (g x).val)) := StackLanguage.Poly.unaryEq.comp (hf.pair hg)
lemma band {f g : A → Bool} (hf : StackLanguage.Poly f) (hg : StackLanguage.Poly g) :
    StackLanguage.Poly (fun x => f x && g x) := StackLanguage.Poly.boolAnd.comp (hf.pair hg)

lemma len_flatMap_ite (l : List ℕ) (p : ℕ → Bool) :
    (l.flatMap (fun k => if p k then [true] else [])).length = l.countP p := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.countP_cons]
    by_cases h : p x <;> simp [h]; omega

lemma countP_range_lt (n r : ℕ) : (List.range n).countP (fun k => decide (k < r)) = min n r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : n < r <;> simp [h] <;> omega

/-- Counting characterization of the integer fourth root. -/
lemma root_count (n : ℕ) :
    ((List.range n).flatMap (fun k => if decide ((k + 1) ^ 4 ≤ n) then [true] else [])).length =
      Nat.nthRoot 4 n := by
  have hle : Nat.nthRoot 4 n ≤ n := by
    rcases Nat.eq_zero_or_pos (Nat.nthRoot 4 n) with h | h
    · omega
    · have h1 := (Nat.le_nthRoot_iff (n := 4) (a := Nat.nthRoot 4 n) (b := n) (by norm_num)).1 le_rfl
      have h2 : Nat.nthRoot 4 n ≤ Nat.nthRoot 4 n ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
  have key : ∀ k, decide ((k + 1) ^ 4 ≤ n) = decide (k < Nat.nthRoot 4 n) := by
    intro k
    rw [decide_eq_decide, ← Nat.le_nthRoot_iff (by norm_num)]
    omega
  rw [len_flatMap_ite (p := fun k => decide ((k + 1) ^ 4 ≤ n))]
  simp only [key]
  rw [countP_range_lt]
  omega

lemma rootPoly : StackLanguage.Poly (fun n : Unary => (⟨Nat.nthRoot 4 n.val⟩ : Unary)) := by
  have hf : StackLanguage.Poly (fun x : Unary × Unary =>
      if decide ((x.2.val + 1) ^ 4 ≤ x.1.val) then (⟨[true]⟩ : BitWord) else ⟨[]⟩) := by
    refine StackLanguage.Poly.cond (ule ((StackLanguage.Poly.unaryPow 4).comp (StackLanguage.Poly.unarySucc.comp StackLanguage.Poly.snd)) StackLanguage.Poly.fst)
      (StackLanguage.Poly.const _) (StackLanguage.Poly.const _)
  have hw := StackLanguage.Poly.wordRange (n := fun n : Unary => n.val) StackLanguage.Poly.id hf
  have hl := StackLanguage.Poly.bitLength.comp hw
  refine hl.of_eq ?_
  intro n
  simp only
  congr 1
  rw [← root_count]
  congr 1
  apply List.flatMap_congr
  intro k _
  split <;> rfl

abbrev X4 := ((Unary × Unary) × Unary) × Unary

lemma entryPoly : StackLanguage.Poly (fun x : X4 =>
    (⟨wordBits (integerWord (ef x.1.1.1.val x.1.1.2.val x.1.2.val x.2.val))⟩ : BitWord)) := by
  have hN : StackLanguage.Poly (fun x : X4 => x.1.1.1) :=
    StackLanguage.Poly.fst.comp (StackLanguage.Poly.fst.comp StackLanguage.Poly.fst)
  have ha : StackLanguage.Poly (fun x : X4 => x.1.1.2) :=
    StackLanguage.Poly.snd.comp (StackLanguage.Poly.fst.comp StackLanguage.Poly.fst)
  have hb : StackLanguage.Poly (fun x : X4 => x.1.2) :=
    StackLanguage.Poly.snd.comp StackLanguage.Poly.fst
  have hc : StackLanguage.Poly (fun x : X4 => x.2) := StackLanguage.Poly.snd
  have he := rootPoly.comp hN
  have hE2 := (StackLanguage.Poly.unaryPow 2).comp he
  have hm := udiv hN hE2
  have hNN := umul hm hE2
  have h16 : StackLanguage.Poly (fun _ : X4 => (⟨16⟩ : Unary)) := StackLanguage.Poly.const _
  have hcond := band (ule h16 hN) (band (ult ha hNN) (band (ult hb hNN) (band (ult hc hNN)
    (ueq (udiv hc he) (uadd (udiv ha hE2) (udiv hb he))))))
  have hr := umul (umod ha hE2) (uadd (uadd (udiv hb he) (umod hb he)) (umod hc he))
  have hrep := StackLanguage.Poly.wordRange (A := X4) hr
    (StackLanguage.Poly.const (A := X4 × Unary) (⟨symBits 1⟩ : BitWord))
  have hpw := StackLanguage.Poly.wordAppend.comp
    ((StackLanguage.Poly.const (A := X4) (⟨symBits 3 ++ symBits 2⟩ : BitWord)).pair
      (StackLanguage.Poly.wordAppend.comp (hrep.pair
        (StackLanguage.Poly.const (A := X4) (⟨symBits 5⟩ : BitWord)))))
  have hall := StackLanguage.Poly.cond hcond hpw
    (StackLanguage.Poly.const (A := X4) (⟨zeroWord⟩ : BitWord))
  refine hall.of_eq ?_
  intro x
  rw [entry_eq]
  unfold cnd rr powWord fourthRoot
  split <;> simp_all

theorem wordPoly : ExplIface.WordPoly := by
  have h2 := StackLanguage.Poly.wordRange (A := (Unary × Unary) × Unary) (n := fun y => y.1.1.val)
    (StackLanguage.Poly.fst.comp StackLanguage.Poly.fst) entryPoly
  have h1 := StackLanguage.Poly.wordRange (A := Unary × Unary) (n := fun y => y.1.val)
    StackLanguage.Poly.fst h2
  have h0 := StackLanguage.Poly.wordRange (A := Unary) (n := fun y => y.val)
    StackLanguage.Poly.id h1
  unfold ExplIface.WordPoly
  refine h0.of_eq ?_
  intro n
  rw [outBits_eq]

end ExplA

-- ===== from Solutions/Sol_EXB.lean

namespace ExplB

open OAI.RationalHitting OAI.RationalHitting.StackLanguage Function


/-- Polynomial growth of a `TimeBound` (copied from OAI's `TimeBound.growth`). -/
theorem tb_growth (p : TimeBound) :
    ∃ C k : ℕ, 0<C ∧ 0<k ∧ ∀ n : ℕ, 1≤n → p.eval n≤C*n^k := by
  induction p with
  | const c =>
    refine ⟨c+1,1,by omega,by omega,?_⟩
    intro n hn
    simp only [TimeBound.eval,pow_one]
    nlinarith only [hn]
  | «variable» => exact ⟨1,1,by omega,by omega,by intro n _; simp [TimeBound.eval]⟩
  | add p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C+D,k+l,by omega,by omega,?_⟩
    intro n hn
    have hp' := (hp n hn).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right hn (Nat.le_add_right k l)))
    have hq' := (hq n hn).trans (Nat.mul_le_mul_left D
      (Nat.pow_le_pow_right hn (Nat.le_add_left l k)))
    simpa only [TimeBound.eval,Nat.add_mul] using Nat.add_le_add hp' hq'
  | mul p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C*D,k+l,Nat.mul_pos hC hD,by omega,?_⟩
    intro n hn
    calc TimeBound.eval (p.mul q) n = p.eval n*q.eval n := rfl
      _ ≤ (C*n^k)*(D*n^l) := Nat.mul_le_mul (hp n hn) (hq n hn)
      _ = (C*D)*n^(k+l) := by rw [pow_add]; ac_rfl

/-! ## Binary (MSB first) to unary conversion in the stack language -/

section Conv
variable {K : Type} [DecidableEq K]

def dblBody (U T : K) : Program K := .seq (.drop U) (.seq (.push T true) (.push T true))
def dbl (U T : K) : Program K := .seq (.loop U (dblBody U T)) (reverse T U)
def convBody (X U T : K) : Program K :=
  .seq (dbl U T) (.branch X .skip (.drop X) (.seq (.drop X) (.push U true)))
def conv (X U T : K) : Program K := .loop X (convBody X U T)

/-- Value of an MSB-first bit list appended to an accumulator. -/
def fold (v : ℕ) (l : List Bool) : ℕ := l.foldl (fun a b => 2*a + cond b 1 0) v

lemma le_fold (v : ℕ) (l : List Bool) : v ≤ fold v l := by
  induction l generalizing v with
  | nil => simp [fold]
  | cons b l ih =>
    have := ih (2*v + cond b 1 0)
    simp only [fold, List.foldl_cons] at this ⊢
    omega

lemma eval_dblLoop {U T : K} (hUT : U ≠ T) (v : ℕ) :
    ∀ (k : ℕ) (s : Store K), s U = List.replicate v true → s T = List.replicate k true →
    Eval (.loop U (dblBody U T)) s (update (update s U []) T (List.replicate (k+2*v) true))
      (6*v+1) := by
  induction v with
  | zero =>
    intro k s hU hT
    have hh : update (update s U []) T (List.replicate (k+2*0) true) = s := by
      (funext j; simp only [Function.update_apply, single]; split_ifs <;> simp_all [List.replicate_succ])
    rw [hh]
    exact Eval.whileNil (by simpa using hU)
  | succ v ih =>
    intro k s hU hT
    set s1 := update s U (List.replicate v true) with h_s1
    set s2 := update s1 T (true :: s1 T) with h_s2
    set s3 := update s2 T (true :: s2 T) with h_s3
    have h1 : Eval (dblBody U T) s s3 5 := by
      have e1 : Eval (Program.drop U) s s1 1 := by
        have := Eval.drop U s
        simpa [s1, hU, List.replicate_succ] using this
      exact Eval.seq e1 (Eval.seq (Eval.push T true s1) (Eval.push T true s2))
    have hs3U : s3 U = List.replicate v true := by simp [s3, s2, s1, hUT]
    have hs3T : s3 T = List.replicate (k+2) true := by
      simp [s3, s2, s1, Ne.symm hUT, hT, List.replicate_succ]
    have h2 := ih (k+2) s3 hs3U hs3T
    have hfin : update (update s3 U []) T (List.replicate (k + 2 + 2 * v) true) =
        update (update s U []) T (List.replicate (k + 2 * (v + 1)) true) := by
      have hk : k + 2 + 2 * v = k + 2 * (v + 1) := by ring
      rw [hk]
      (funext j; simp only [Function.update_apply, single]; split_ifs <;> simp_all [List.replicate_succ])
    rw [hfin] at h2
    have := Eval.whileCons (k := U) (p := dblBody U T) (by simp [hU, List.replicate_succ]) h1 h2
    convert this using 1
    ring

lemma eval_dbl {U T : K} (hUT : U ≠ T) (v : ℕ) (s : Store K)
    (hU : s U = List.replicate v true) (hT : s T = []) :
    Eval (dbl U T) s (update s U (List.replicate (2*v) true)) (10*v+3) := by
  have h1 := eval_dblLoop hUT v 0 s hU (by simpa using hT)
  set sp := update (update s U []) T (List.replicate (0 + 2 * v) true) with h_sp
  have h2 := eval_reverse (Ne.symm hUT) sp
  have hfin : update (update sp T []) U ((sp T).reverse ++ sp U) =
      update s U (List.replicate (2*v) true) := by
    (funext j; simp only [Function.update_apply, single]; split_ifs <;> simp_all [List.replicate_succ])
  rw [hfin] at h2
  have hlen : (sp T).length = 2*v := by simp [sp]
  rw [hlen] at h2
  have e : 10*v+3 = 1 + (6*v+1) + (2*(2*v)+1) := by ring
  rw [e]
  exact Eval.seq h1 h2

lemma eval_convBody {X U T : K} (hXU : X ≠ U) (hXT : X ≠ T) (hUT : U ≠ T)
    (b : Bool) (l : List Bool) (v : ℕ) (s : Store K)
    (hX : s X = b :: l) (hU : s U = List.replicate v true) (hT : s T = []) :
    ∃ t, t ≤ 10*v+8 ∧ Eval (convBody X U T) s
      (update (update s X l) U (List.replicate (2*v + cond b 1 0) true)) t := by
  have hUX : U ≠ X := Ne.symm hXU
  have hTX : T ≠ X := Ne.symm hXT
  have hTU : T ≠ U := Ne.symm hUT
  have h1 := eval_dbl hUT v s hU hT
  set s1 := update s U (List.replicate (2*v) true) with h_s1
  have hs1X : s1 X = b :: l := by simp [s1, hXU, hX]
  cases b with
  | false =>
    have h2 : Eval (Program.branch X .skip (.drop X) (.seq (.drop X) (.push U true))) s1
        (update s1 X l) (1+1) := by
      refine Eval.branchFalse hs1X ?_
      have := Eval.drop X s1
      simpa [hs1X] using this
    have hfin : update s1 X l = update (update s X l) U (List.replicate (2*v + cond false 1 0) true) := by
      (funext j; simp only [Function.update_apply, single]; split_ifs <;> simp_all [List.replicate_succ])
    rw [hfin] at h2
    exact ⟨_, by omega, Eval.seq h1 h2⟩
  | true =>
    set s2 := update s1 X l with h_s2
    have h2 : Eval (Program.branch X .skip (.drop X) (.seq (.drop X) (.push U true))) s1
        (update s2 U (true :: s2 U)) (1+(1+1+1)) := by
      refine Eval.branchTrue hs1X ?_
      have e1 : Eval (Program.drop X) s1 s2 1 := by
        have := Eval.drop X s1
        simpa [s2, hs1X] using this
      exact Eval.seq e1 (Eval.push U true s2)
    have hfin : update s2 U (true :: s2 U) =
        update (update s X l) U (List.replicate (2*v + cond true 1 0) true) := by
      (funext j; simp only [Function.update_apply, single]; split_ifs <;> simp_all [List.replicate_succ])
    rw [hfin] at h2
    exact ⟨_, by omega, Eval.seq h1 h2⟩

lemma eval_conv {X U T : K} (hXU : X ≠ U) (hXT : X ≠ T) (hUT : U ≠ T) (l : List Bool) :
    ∀ (v : ℕ) (s : Store K), s X = l → s U = List.replicate v true → s T = [] →
    ∃ t, t ≤ l.length * (10 * fold v l + 9) + 1 ∧
      Eval (conv X U T) s (update (update s X []) U (List.replicate (fold v l) true)) t := by
  have hUX : U ≠ X := Ne.symm hXU
  have hTX : T ≠ X := Ne.symm hXT
  have hTU : T ≠ U := Ne.symm hUT
  induction l with
  | nil =>
    intro v s hX hU hT
    refine ⟨1, by simp, ?_⟩
    have hh : update (update s X []) U (List.replicate (fold v []) true) = s := by
      funext j; simp only [Function.update_apply]; split_ifs <;> simp_all [fold]
    rw [hh]
    exact Eval.whileNil hX
  | cons b l ih =>
    intro v s hX hU hT
    obtain ⟨t1, ht1, h1⟩ := eval_convBody hXU hXT hUT b l v s hX hU hT
    set s1 := update (update s X l) U (List.replicate (2*v + cond b 1 0) true) with h_s1
    obtain ⟨t2, ht2, h2⟩ := ih (2*v + cond b 1 0) s1 (by simp [s1, hXU])
      (by simp [s1]) (by simp [s1, hTU, hTX, hT])
    have hF : fold (2*v + cond b 1 0) l = fold v (b :: l) := by simp [fold]
    rw [hF] at h2 ht2
    have hfin : update (update s1 X []) U (List.replicate (fold v (b :: l)) true) =
        update (update s X []) U (List.replicate (fold v (b :: l)) true) := by
      (funext j; simp only [Function.update_apply, single]; split_ifs <;> simp_all [List.replicate_succ])
    rw [hfin] at h2
    have hle : v ≤ fold v (b :: l) := le_fold v (b :: l)
    refine ⟨1 + t1 + t2, ?_, Eval.whileCons (by simp [hX]) h1 h2⟩
    simp only [List.length_cons]
    nlinarith

end Conv

/-! ## Bits of `n` -/

def bitsMSB (n : ℕ) : List Bool := ((Nat.digits 2 n).reverse).map (fun d => decide (d = 1))

lemma fold_reverse (L : List ℕ) (hL : ∀ d ∈ L, d < 2) (a : ℕ) :
    fold a ((L.reverse).map (fun d => decide (d = 1))) = a * 2 ^ L.length + Nat.ofDigits 2 L := by
  induction L generalizing a with
  | nil => simp [fold]
  | cons d L ih =>
    have hd : d < 2 := hL d (by simp)
    have ih' := ih (fun x hx => hL x (by simp [hx])) a
    simp only [fold] at ih' ⊢
    rw [List.reverse_cons, List.map_append, List.foldl_append, ih']
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      List.length_cons, Nat.ofDigits_cons, pow_succ]
    interval_cases d <;> simp <;> ring

lemma fold_bitsMSB (n : ℕ) : fold 0 (bitsMSB n) = n := by
  unfold bitsMSB
  rw [fold_reverse _ (fun d hd => Nat.digits_lt_base (by norm_num) hd), Nat.ofDigits_digits]
  simp

lemma bitsMSB_length_le (n : ℕ) : (bitsMSB n).length ≤ n := by
  unfold bitsMSB
  simp only [List.length_map, List.length_reverse]
  exact (Nat.digits_length_le_iff (by norm_num) n).2 (Nat.lt_two_pow_self)

lemma bitsMSB_ne_nil (n : ℕ) (hn : 0 < n) : bitsMSB n ≠ [] := by
  unfold bitsMSB
  simp [Nat.digits_ne_nil_iff_ne_zero, hn.ne']

lemma binary4_eq (n : ℕ) (hn : 0 < n) :
    ExplIface.binary4 n = (bitsMSB n).map OAI.RationalHitting.TMTime.InputAdapter.raw := by
  unfold ExplIface.binary4 bitsMSB
  rw [if_neg hn.ne', List.map_map]
  apply List.map_congr_left
  intro d hd
  have hd2 : d < 2 := Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)
  interval_cases d <;> rfl

lemma raw4_eq : ExplIface.raw4 = OAI.RationalHitting.TMTime.OutputAdapter.raw := by
  funext b; cases b <;> rfl

/-! ## Main construction -/

theorem fin4Machine (h : ExplIface.WordPoly) : ExplIface.Fin4Machine := by
  classical
  obtain ⟨P0⟩ := h
  -- recode to raw unary input words and raw output words
  let P1 : Procedure (fun n : Unary => unaryCode n.val) _root_.id
      (fun n : Unary => ExplIface.outBits n.val) :=
    P0.recode _ _ _ _root_.id (by intro a; rfl) (by intro a; rfl)
  let P : Procedure (fun n : Unary => unaryCode n.val) _root_.id
      (List.reverse ∘ fun n : Unary => ExplIface.outBits n.val) :=
    Procedure.reverseWord.comp P1
  letI := P.finite
  letI := P.decEq
  let K := P.Registers ⊕ Fin 2
  let X : K := Sum.inr 0
  let T : K := Sum.inr 1
  let U : K := Sum.inl P.input
  let prog : Program K := .seq (conv X U T) (P.program.rename Sum.inl)
  obtain ⟨m, G, D, hD, hG⟩ := Compiler.raw_compilation prog X (Sum.inl P.output)
  obtain ⟨Cb, kb, hCb, hkb, hb⟩ := tb_growth P.bound
  refine ⟨m, G, D * (Cb * 3 + 30) ^ 2, 2 * (kb + 2), ?_⟩
  intro n hn
  have hXU : X ≠ U := Sum.inr_ne_inl
  have hXT : X ≠ T := fun h => absurd (Sum.inr_injective h) (by decide)
  have hUT : U ≠ T := Sum.inl_ne_inr
  -- conversion phase
  obtain ⟨t1, ht1, h1⟩ := eval_conv hXU hXT hUT (bitsMSB n) 0 (single X (bitsMSB n))
    (by simp) (by simp [single_other _ (Ne.symm hXU)]) (by simp [single_other _ (Ne.symm hXT)])
  rw [fold_bitsMSB] at h1 ht1
  have hstore : update (update (single X (bitsMSB n)) X []) U (List.replicate n true) =
      single U (unaryCode n) := by
    funext j; simp only [Function.update_apply, single]; split_ifs <;> simp_all [unaryCode]
  rw [hstore] at h1
  -- procedure phase
  obtain ⟨t2, ht2, h2⟩ := P.correct ⟨n⟩
  have h2' := h2.rename_single (L := K) Sum.inl Sum.inl_injective
  have hsize := P.size ⟨n⟩
  simp only [Function.comp_apply, id_eq, unaryCode_length] at h2' hsize ht2
  have hall := Eval.seq h1 h2'
  obtain ⟨u, hu, a, ha, hha, hta⟩ := hG (bitsMSB n) (ExplIface.outBits n) (1 + t1 + t2)
    (bitsMSB_ne_nil n hn) (by simpa [single] using hall)
  refine ⟨u, ?_, a, ?_, hha, ?_⟩
  · -- polynomial bound
    have hn1 : 1 ≤ n + 1 := by omega
    have hB : P.bound.eval (n + 1) ≤ Cb * (n + 1) ^ kb := hb (n + 1) hn1
    have hlenw := bitsMSB_length_le n
    have hxs : (ExplIface.outBits n).length ≤ P.bound.eval (n + 1) := by
      simpa using hsize
    have hp1 : (n + 1) ≤ (n + 1) ^ (kb + 2) := by
      calc n + 1 = (n+1)^1 := by ring
        _ ≤ (n + 1) ^ (kb + 2) := Nat.pow_le_pow_right hn1 (by omega)
    have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ (kb + 2) := Nat.pow_le_pow_right hn1 (by omega)
    have hpk : (n + 1) ^ kb ≤ (n + 1) ^ (kb + 2) := Nat.pow_le_pow_right hn1 (by omega)
    have h1le : 1 ≤ (n + 1) ^ (kb + 2) := Nat.one_le_pow _ _ (by omega)
    have ht1' : t1 ≤ 10 * (n + 1) ^ 2 := by
      have : (bitsMSB n).length * (10 * n + 9) + 1 ≤ 10 * (n+1)^2 := by
        have := Nat.mul_le_mul_right (10 * n + 9) hlenw
        nlinarith
      omega
    have htot : (bitsMSB n).length + (1 + t1 + t2) + (ExplIface.outBits n).length + 3 ≤
        (Cb * 3 + 30) * (n + 1) ^ (kb + 2) := by
      have e1 : Cb * (n + 1) ^ kb ≤ Cb * (n + 1) ^ (kb + 2) := Nat.mul_le_mul_left _ hpk
      nlinarith
    calc u ≤ D * ((bitsMSB n).length + (1 + t1 + t2) + (ExplIface.outBits n).length + 3) ^ 2 := hu
      _ ≤ D * ((Cb * 3 + 30) * (n + 1) ^ (kb + 2)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htot 2)
      _ = D * (Cb * 3 + 30) ^ 2 * (n + 1) ^ (2 * (kb + 2)) := by ring
  · rw [binary4_eq n hn]; exact ha
  · rw [hta, raw4_eq]

end ExplB

-- ===== from Solutions/Sol_EXC.lean

namespace ExplC

open Turing

section TapeLemmas
variable {Γ : Type} [Inhabited Γ]

/-- Tape whose (finite) content is `C`, with the head at index `i` of `C`. -/
def tapeAt (C : List Γ) (i : ℕ) : Tape Γ := Tape.mk₂ ((C.take i).reverse) (C.drop i)

lemma mk_append_default (l : List Γ) : ListBlank.mk (l ++ [default]) = ListBlank.mk l := by
  apply Quotient.sound
  exact Or.inr ⟨1, by simp⟩

lemma tapeAt_head (C : List Γ) (i : ℕ) : (tapeAt C i).head = C.getD i default := by
  simp only [tapeAt, Tape.mk₂, Tape.mk'_head, ListBlank.head_mk]
  rw [List.getD_eq_getElem?_getD]
  cases h : C.drop i with
  | nil =>
    have : C.length ≤ i := List.drop_eq_nil_iff.mp h
    simp [List.getElem?_eq_none this]
  | cons x xs =>
    have hx : C[i]? = some x := by
      rw [← List.head?_drop, h]; rfl
    simp [hx]

lemma tapeAt_move_right (C : List Γ) (i : ℕ) (hi : i < C.length) :
    (tapeAt C i).move Dir.right = tapeAt C (i + 1) := by
  have h1 : C.drop i = C[i] :: C.drop (i + 1) := List.drop_eq_getElem_cons hi
  simp only [tapeAt, Tape.mk₂, Tape.move_right_mk', ListBlank.head_mk, ListBlank.tail_mk,
    ListBlank.cons_mk, h1, List.headI_cons, List.tail_cons, List.take_succ_eq_append_getElem hi,
    List.reverse_append, List.reverse_singleton, List.singleton_append]

lemma tapeAt_move_left (C : List Γ) (i : ℕ) (hi : i < C.length) :
    (tapeAt C (i + 1)).move Dir.left = tapeAt C i := by
  rw [← tapeAt_move_right C i hi, Tape.move_right_left]

lemma tapeAt_move_left_zero (C : List Γ) :
    (tapeAt C 0).move Dir.left = tapeAt (default :: C) 0 := by
  simp only [tapeAt, Tape.mk₂, Tape.move_left_mk', ListBlank.head_mk, ListBlank.tail_mk,
    ListBlank.cons_mk, List.take_zero, List.reverse_nil, List.drop_zero]
  rfl

lemma tapeAt_write (C : List Γ) (i : ℕ) (hi : i < C.length) (b : Γ) :
    (tapeAt C i).write b = tapeAt (C.set i b) i := by
  have h1 : C.drop i = C[i] :: C.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hs : C.set i b = C.take i ++ b :: C.drop (i + 1) := by rw [List.set_eq_take_append_cons_drop, if_pos hi]
  have hl : (C.take i).length = i := List.length_take_of_le hi.le
  simp only [tapeAt, Tape.mk₂, Tape.write_mk', ListBlank.tail_mk, ListBlank.cons_mk, h1,
    List.tail_cons, hs]
  rw [List.take_left' hl, List.drop_left' hl]

lemma tapeAt_append_default (C : List Γ) (i : ℕ) (hi : i ≤ C.length) :
    tapeAt (C ++ [default]) i = tapeAt C i := by
  simp only [tapeAt, Tape.mk₂]
  rw [List.take_append_of_le_length hi, List.drop_append_of_le_length hi, mk_append_default]

lemma tapeAt_cons_default (C : List Γ) (i : ℕ) :
    tapeAt (default :: C) (i + 1) = tapeAt C i := by
  simp only [tapeAt, Tape.mk₂, List.take_succ_cons, List.drop_succ_cons, List.reverse_cons]
  congr 1
  exact mk_append_default _

lemma tapeAt_zero_right₀ (C : List Γ) : (tapeAt C 0).right₀ = ListBlank.mk C := by
  simp [tapeAt, Tape.mk₂]

lemma tapeAt_mk₁ (C : List Γ) : Tape.mk₁ C = tapeAt C 0 := by
  simp [tapeAt, Tape.mk₁]

end TapeLemmas

/-! ## The decoder machine over `Fin 8`. -/

abbrev Sym := Fin 8

inductive DS where
  | c0 | c1 | g0
  | e1 (b2 : Bool) | r1 (b2 : Bool)
  | e2 (b2 b1 : Bool) | r2 (b2 b1 : Bool)
  | e3 (b2 b1 b0 : Bool)
  | wl (s : Sym) | rt | home | done
  deriving DecidableEq, Fintype

instance : Inhabited DS := ⟨DS.c0⟩

/-- Symbol decoded from three bits (least significant first). -/
def decode (b0 b1 b2 : Bool) : Sym :=
  ⟨b0.toNat + 2 * b1.toNat + 4 * b2.toNat, by cases b0 <;> cases b1 <;> cases b2 <;> decide⟩

lemma decode_symBits (s : Sym) :
    decode (s.val.testBit 0) (s.val.testBit 1) (s.val.testBit 2) = s := by
  revert s; decide

/-- Bit cells after the conversion pass. -/
def cell (b : Bool) : Sym := if b then 7 else 6

/-- Bit cells as produced by the first machine (the 1/2 digits). -/
def rawCell (b : Bool) : Sym := if b then 2 else 1

def isCell (a : Sym) : Option Bool := if a = 6 then some false else if a = 7 then some true else none

def decoder : TM0.Machine Sym DS
  | .c0, a => if a = 1 then some (.c1, .write 6) else if a = 2 then some (.c1, .write 7)
      else if a = 0 then some (.g0, .move Dir.left) else none
  | .c1, _ => some (.c0, .move Dir.right)
  | .g0, a => match isCell a with
      | some b => some (.e1 b, .write 0)
      | none => if a = 0 then none else some (.home, .move Dir.left)
  | .e1 b2, _ => some (.r1 b2, .move Dir.left)
  | .r1 b2, a => match isCell a with
      | some b => some (.e2 b2 b, .write 0)
      | none => none
  | .e2 b2 b1, _ => some (.r2 b2 b1, .move Dir.left)
  | .r2 b2 b1, a => match isCell a with
      | some b => some (.e3 b2 b1 b, .write 0)
      | none => none
  | .e3 b2 b1 b0, _ => some (.wl (decode b0 b1 b2), .move Dir.left)
  | .wl s, a => if a = 0 then some (.rt, .write s) else some (.wl s, .move Dir.left)
  | .rt, a => if a = 0 then some (.g0, .move Dir.left) else some (.rt, .move Dir.right)
  | .home, a => if a = 0 then some (.done, .move Dir.right) else some (.home, .move Dir.left)
  | .done, _ => none

open OAI.RationalHitting.TMTime in
lemma exec_add {α : Type*} (step : α → Option α) (s t : ℕ) (a : α) :
    exec step (s+t) a = (exec step s a).bind (exec step t) := by
  induction s generalizing a with
  | zero => simp [exec]
  | succ s ih =>
    simp only [Nat.succ_add,exec,ih,Option.bind_assoc]

open OAI.RationalHitting.TMTime in
lemma exec_trans {α : Type*} {step : α → Option α} {s t : ℕ} {a b c : α}
    (h : exec step s a = some b) (h' : exec step t b = some c) :
    exec step (s+t) a = some c := by rw [exec_add,h,Option.bind_some,h']

open OAI.RationalHitting.TMTime in
lemma exec_one {α : Type*} {step : α → Option α} {a b : α} (h : step a = some b) :
    exec step 1 a = some b := by simp [exec, h]

open OAI.RationalHitting.TMTime in
lemma exec_succ_of {α : Type*} {step : α → Option α} {a b c : α} {t : ℕ}
    (h : step a = some b) (h' : exec step t b = some c) : exec step (t + 1) a = some c := by
  simp [exec, h, h']

open OAI.RationalHitting.TMTime

abbrev DCfg := TM0.Cfg Sym DS

lemma stepM {q q' : DS} {T : Tape Sym} {d : Dir}
    (h : decoder q T.head = some (q', TM0.Stmt.move d)) :
    TM0.step decoder ⟨q, T⟩ = some ⟨q', T.move d⟩ := by
  simp [TM0.step, h]

lemma stepW {q q' : DS} {T : Tape Sym} {b : Sym}
    (h : decoder q T.head = some (q', TM0.Stmt.write b)) :
    TM0.step decoder ⟨q, T⟩ = some ⟨q', T.write b⟩ := by
  simp [TM0.step, h]

lemma sym_default : (default : Sym) = 0 := rfl

lemma walkL (q : DS) (hq : ∀ a : Sym, a ≠ 0 → decoder q a = some (q, TM0.Stmt.move Dir.left)) :
    ∀ (k : ℕ) (C : List Sym), k ≤ C.length → (∀ j, j < k → C.getD j 0 ≠ 0) →
      exec (TM0.step decoder) k ⟨q, (tapeAt C k).move Dir.left⟩ =
        some ⟨q, tapeAt (0 :: C) 0⟩ := by
  intro k
  induction k with
  | zero =>
    intro C _ _
    simp [exec, tapeAt_move_left_zero]
  | succ k ih =>
    intro C hk hC
    rw [tapeAt_move_left C k (by omega)]
    have hh : (tapeAt C k).head ≠ 0 := by
      rw [tapeAt_head]; exact hC k (by omega)
    exact exec_succ_of (stepM (hq _ hh)) (ih C (by omega) (fun j hj => hC j (by omega)))

lemma walkR (q : DS) (hq : ∀ a : Sym, a ≠ 0 → decoder q a = some (q, TM0.Stmt.move Dir.right)) :
    ∀ (k i : ℕ) (C : List Sym), i + k = C.length →
      (∀ j, i ≤ j → j < C.length → C.getD j 0 ≠ 0) →
      exec (TM0.step decoder) k ⟨q, tapeAt C i⟩ = some ⟨q, tapeAt C C.length⟩ := by
  intro k
  induction k with
  | zero =>
    intro i C h _
    simp only [exec]; rw [show i = C.length by omega]
  | succ k ih =>
    intro i C h hC
    have hh : (tapeAt C i).head ≠ 0 := by
      rw [tapeAt_head]; exact hC i le_rfl (by omega)
    refine exec_succ_of (stepM (hq _ hh)) ?_
    rw [tapeAt_move_right C i (by omega)]
    exact ih (i + 1) C (by omega) (fun j hj hj' => hC j (by omega) hj')

lemma getD_append_len (L R : List Sym) (d : Sym) : (L ++ R).getD L.length d = R.getD 0 d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

lemma decoder_wl (s a : Sym) (ha : a ≠ 0) : decoder (.wl s) a = some (.wl s, TM0.Stmt.move Dir.left) := by
  simp [decoder, ha]

lemma decoder_home (a : Sym) (ha : a ≠ 0) : decoder .home a = some (.home, TM0.Stmt.move Dir.left) := by
  simp [decoder, ha]

lemma decoder_rt (a : Sym) (ha : a ≠ 0) : decoder .rt a = some (.rt, TM0.Stmt.move Dir.right) := by
  simp [decoder, ha]

/-- Conversion pass: rewrite the 1/2 digits into the cell symbols 6/7. -/
lemma convert : ∀ (Q P : List Bool), P ++ Q ≠ [] →
    exec (TM0.step decoder) (2 * Q.length + 1)
      ⟨.c0, tapeAt (P.map cell ++ Q.map rawCell) P.length⟩ =
      some ⟨.g0, tapeAt ((P ++ Q).map cell) ((P ++ Q).length - 1)⟩ := by
  intro Q
  induction Q with
  | nil =>
    intro P hP
    simp only [List.map_nil, List.append_nil, List.length_nil, Nat.mul_zero, Nat.zero_add] at hP ⊢
    have hlen : 0 < P.length := List.length_pos_iff.mpr hP
    have hh : (tapeAt (P.map cell) P.length).head = 0 := by
      rw [tapeAt_head]; simp [List.getD_eq_getElem?_getD]
    have hm := tapeAt_move_left (P.map cell) (P.length - 1) (by simp; omega)
    rw [show P.length - 1 + 1 = P.length by omega] at hm
    refine exec_one (stepM (q' := .g0) (d := Dir.left) ?_) |>.trans ?_
    · rw [hh]; rfl
    · rw [hm]
  | cons b Q ih =>
    intro P hP
    have hlen : P.length < (P.map cell ++ (b :: Q).map rawCell).length := by simp
    have hh : (tapeAt (P.map cell ++ (b :: Q).map rawCell) P.length).head = rawCell b := by
      rw [tapeAt_head]
      have := getD_append_len (P.map cell) ((b :: Q).map rawCell) default
      rw [List.length_map] at this
      rw [this]; simp
    have hw : decoder .c0 (rawCell b) = some (.c1, TM0.Stmt.write (cell b)) := by
      cases b <;> rfl
    have hset : (P.map cell ++ (b :: Q).map rawCell).set P.length (cell b) =
        (P ++ [b]).map cell ++ Q.map rawCell := by
      rw [List.set_append_right _ _ (by simp)]
      simp
    rw [show 2 * (b :: Q).length + 1 = (2 * Q.length + 1) + 2 by simp; ring]
    rw [Nat.add_comm]
    refine exec_trans (s := 2) ?_ ?_ (b := ⟨.c0, tapeAt ((P ++ [b]).map cell ++ Q.map rawCell) (P ++ [b]).length⟩)
    · refine exec_succ_of (stepW (hh ▸ hw)) ?_
      rw [tapeAt_write _ _ hlen, hset]
      refine exec_one (stepM (q' := .c0) (d := Dir.right) rfl) |>.trans ?_
      rw [tapeAt_move_right _ _ (by simp)]
      simp
    · have := ih (P ++ [b]) (by simp)
      simpa using this

lemma isCell_cell (b : Bool) : isCell (cell b) = some b := by cases b <;> rfl

lemma set_last3 (X : List Sym) (a b c d : Sym) :
    (X ++ [a, b, c]).set (X.length + 2) d = X ++ [a, b, d] := by
  rw [List.set_append_right _ _ (by omega)]; simp

lemma set_mid3 (X : List Sym) (a b c d : Sym) :
    (X ++ [a, b, c]).set (X.length + 1) d = X ++ [a, d, c] := by
  rw [List.set_append_right _ _ (by omega)]; simp

lemma set_first3 (X : List Sym) (a b c d : Sym) :
    (X ++ [a, b, c]).set X.length d = X ++ [d, b, c] := by
  rw [List.set_append_right _ _ (by omega)]; simp

lemma head3 (X : List Sym) (a b c : Sym) (k : ℕ) (hk : k < 3) :
    (tapeAt (X ++ [a, b, c]) (X.length + k)).head = [a, b, c].getD k 0 := by
  rw [tapeAt_head, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega)]
  simp

/-- One decoding round: erase the last 3-bit group, write its symbol to the left
of the content, and return to the (new) last bit. -/
lemma iter (X : List Sym) (hX : ∀ x ∈ X, x ≠ 0) (b0 b1 b2 : Bool)
    (hs : decode b0 b1 b2 ≠ 0) :
    exec (TM0.step decoder) (2 * X.length + 9)
      ⟨.g0, tapeAt (X ++ [cell b0, cell b1, cell b2]) (X.length + 2)⟩ =
      some ⟨.g0, tapeAt (decode b0 b1 b2 :: X) X.length⟩ := by
  set s := decode b0 b1 b2 with hsdef
  have hlen : ∀ k, k < 3 → X.length + k < (X ++ [cell b0, cell b1, cell b2]).length := by
    intro k hk; simp; omega
  -- step 1: erase b2
  have h1 : TM0.step decoder ⟨.g0, tapeAt (X ++ [cell b0, cell b1, cell b2]) (X.length + 2)⟩ =
      some ⟨.e1 b2, tapeAt (X ++ [cell b0, cell b1, 0]) (X.length + 2)⟩ := by
    rw [stepW (q' := .e1 b2) (b := 0)]
    · rw [tapeAt_write _ _ (hlen 2 (by omega)), set_last3]
    · rw [head3 X _ _ _ 2 (by omega)]; simp [decoder, isCell_cell]
  have h2 : TM0.step decoder ⟨.e1 b2, tapeAt (X ++ [cell b0, cell b1, 0]) (X.length + 2)⟩ =
      some ⟨.r1 b2, tapeAt (X ++ [cell b0, cell b1, 0]) (X.length + 1)⟩ := by
    rw [stepM (q' := .r1 b2) (d := Dir.left) rfl, tapeAt_move_left _ _ (by simp)]
  have h3 : TM0.step decoder ⟨.r1 b2, tapeAt (X ++ [cell b0, cell b1, 0]) (X.length + 1)⟩ =
      some ⟨.e2 b2 b1, tapeAt (X ++ [cell b0, 0, 0]) (X.length + 1)⟩ := by
    rw [stepW (q' := .e2 b2 b1) (b := 0)]
    · rw [tapeAt_write _ _ (by simp), set_mid3]
    · rw [head3 X _ _ _ 1 (by omega)]; simp [decoder, isCell_cell]
  have h4 : TM0.step decoder ⟨.e2 b2 b1, tapeAt (X ++ [cell b0, 0, 0]) (X.length + 1)⟩ =
      some ⟨.r2 b2 b1, tapeAt (X ++ [cell b0, 0, 0]) X.length⟩ := by
    rw [stepM (q' := .r2 b2 b1) (d := Dir.left) rfl, tapeAt_move_left _ _ (by simp)]
  have hX3 : tapeAt (X ++ [(0 : Sym), 0, 0]) X.length = tapeAt X X.length := by
    have e : X ++ [(0 : Sym), 0, 0] = ((X ++ [default]) ++ [default]) ++ [default] := by simp
    rw [e, tapeAt_append_default _ _ (by simp), tapeAt_append_default _ _ (by simp),
      tapeAt_append_default _ _ le_rfl]
  have h5 : TM0.step decoder ⟨.r2 b2 b1, tapeAt (X ++ [cell b0, 0, 0]) X.length⟩ =
      some ⟨.e3 b2 b1 b0, tapeAt X X.length⟩ := by
    rw [stepW (q' := .e3 b2 b1 b0) (b := 0)]
    · rw [tapeAt_write _ _ (by simp), set_first3, hX3]
    · have := head3 X (cell b0) 0 0 0 (by omega)
      rw [Nat.add_zero] at this
      rw [this]; simp [decoder, isCell_cell]
  have h6 : TM0.step decoder ⟨.e3 b2 b1 b0, tapeAt X X.length⟩ =
      some ⟨.wl s, (tapeAt X X.length).move Dir.left⟩ := stepM rfl
  have h7 := walkL (.wl s) (decoder_wl s) X.length X le_rfl (by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact hX _ (List.getElem_mem hj))
  have h8 : TM0.step decoder ⟨.wl s, tapeAt (0 :: X) 0⟩ = some ⟨.rt, tapeAt (s :: X) 0⟩ := by
    rw [stepW (q' := .rt) (b := s)]
    · rw [tapeAt_write _ _ (by simp)]; rfl
    · rw [tapeAt_head]; simp [decoder]
  have h9 := walkR .rt decoder_rt (X.length + 1) 0 (s :: X) (by simp) (by
    intro j _ hj
    cases j with
    | zero => simpa using hs
    | succ j =>
      simp only [List.getD_cons_succ]
      simp only [List.length_cons] at hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact hX _ (List.getElem_mem _))
  have h10 : TM0.step decoder ⟨.rt, tapeAt (s :: X) (s :: X).length⟩ =
      some ⟨.g0, tapeAt (s :: X) X.length⟩ := by
    rw [stepM (q' := .g0) (d := Dir.left)]
    · rw [show (s :: X).length = X.length + 1 by simp, tapeAt_move_left _ _ (by simp)]
    · rw [tapeAt_head]; simp [decoder, List.getD_eq_getElem?_getD]
  have e : 2 * X.length + 9 = 6 + (X.length + (((X.length + 1) + 1) + 1)) := by ring
  rw [e]
  refine exec_trans (s := 6) (exec_succ_of h1 (exec_succ_of h2 (exec_succ_of h3 (exec_succ_of h4
    (exec_succ_of h5 (exec_one h6)))))) (exec_trans h7 (exec_succ_of h8 (exec_trans (s := X.length + 1) h9 (exec_one h10))))

def Valid (a : Sym) : Prop := a ≠ 0 ∧ a ≠ 6 ∧ a ≠ 7

instance (a : Sym) : Decidable (Valid a) := by unfold Valid; infer_instance

def cells (U : List Sym) : List Sym := (ExplIface.wordBits U).map cell

lemma cells_snoc (U : List Sym) (s : Sym) :
    cells (U ++ [s]) = cells U ++
      [cell (s.val.testBit 0), cell (s.val.testBit 1), cell (s.val.testBit 2)] := by
  simp [cells, ExplIface.wordBits, ExplIface.symBits]

lemma cells_length (U : List Sym) : (cells U).length = 3 * U.length := by
  induction U with
  | nil => simp [cells, ExplIface.wordBits]
  | cons a U ih =>
    simp only [cells, ExplIface.wordBits, List.flatMap_cons, List.map_append, List.length_append,
      List.length_map] at ih ⊢
    simp [ExplIface.symBits, ih]; ring

lemma cells_ne_zero (U : List Sym) : ∀ x ∈ cells U, x ≠ 0 := by
  intro x hx
  simp only [cells, List.mem_map] at hx
  obtain ⟨b, _, rfl⟩ := hx
  cases b <;> decide

lemma loop : ∀ (U O : List Sym), (∀ x ∈ O, Valid x) → (∀ x ∈ U, Valid x) →
    ∃ t ≤ U.length * (2 * (O.length + 3 * U.length) + 9),
      exec (TM0.step decoder) t ⟨.g0, tapeAt (O ++ cells U) ((O ++ cells U).length - 1)⟩ =
        some ⟨.g0, tapeAt (U ++ O) ((U ++ O).length - 1)⟩ := by
  intro U
  induction U using List.reverseRecOn with
  | nil =>
    intro O _ _
    exact ⟨0, Nat.zero_le _, by simp [exec, cells, ExplIface.wordBits]⟩
  | append_singleton U s ih =>
    intro O hO hU
    have hs : Valid s := hU s (by simp)
    set X := O ++ cells U with hXdef
    have hX : ∀ x ∈ X, x ≠ 0 := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact (hO x h).1
      · exact cells_ne_zero U x h
    have hit := iter X hX (s.val.testBit 0) (s.val.testBit 1) (s.val.testBit 2)
      (by rw [decode_symBits]; exact hs.1)
    rw [decode_symBits] at hit
    have hc : O ++ cells (U ++ [s]) =
        X ++ [cell (s.val.testBit 0), cell (s.val.testBit 1), cell (s.val.testBit 2)] := by
      rw [cells_snoc, hXdef, List.append_assoc]
    have hpos : (O ++ cells (U ++ [s])).length - 1 = X.length + 2 := by
      rw [hc]; simp
    obtain ⟨t, ht, he⟩ := ih (s :: O) (by
      intro x hx; rcases List.mem_cons.mp hx with h | h
      · exact h ▸ hs
      · exact hO x h) (fun x hx => hU x (by simp [hx]))
    have hsX : s :: X = (s :: O) ++ cells U := by rw [hXdef]; rfl
    have hXlen : X.length = ((s :: O) ++ cells U).length - 1 := by rw [← hsX]; simp
    refine ⟨2 * X.length + 9 + t, ?_, ?_⟩
    · have hXl : X.length = O.length + 3 * U.length := by rw [hXdef]; simp [cells_length]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_cons] at ht ⊢
      rw [hXl]
      nlinarith
    · rw [hpos, hc]
      refine exec_trans hit ?_
      rw [hsX, hXlen, he]
      simp

lemma finish (W : List Sym) (hW : W ≠ []) (hv : ∀ x ∈ W, Valid x) :
    exec (TM0.step decoder) (W.length + 1) ⟨.g0, tapeAt W (W.length - 1)⟩ =
      some ⟨.done, tapeAt W 0⟩ := by
  have hlen : 0 < W.length := List.length_pos_iff.mpr hW
  have hlast : W.getD (W.length - 1) 0 ∈ W := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  obtain ⟨h0, h6, h7⟩ := hv _ hlast
  have h1 : TM0.step decoder ⟨.g0, tapeAt W (W.length - 1)⟩ =
      some ⟨.home, (tapeAt W (W.length - 1)).move Dir.left⟩ := by
    apply stepM
    rw [tapeAt_head]
    generalize W.getD (W.length - 1) 0 = a at h0 h6 h7 ⊢
    simp [decoder, isCell, h0, h6, h7]
  have h2 := walkL .home decoder_home (W.length - 1) W (by omega) (by
    intro j hj
    have hm : W.getD j 0 ∈ W := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    exact (hv _ hm).1)
  have h3 : TM0.step decoder ⟨.home, tapeAt (0 :: W) 0⟩ = some ⟨.done, tapeAt W 0⟩ := by
    rw [stepM (q' := .done) (d := Dir.right)]
    · rw [tapeAt_move_right _ _ (by simp)]
      exact congrArg _ (congrArg _ (tapeAt_cons_default W 0))
    · rw [tapeAt_head]; simp [decoder]
  rw [show W.length + 1 = 1 + ((W.length - 1) + 1) by omega]
  exact exec_trans (exec_one h1) (exec_trans h2 (exec_one h3))

theorem decode_run (W : List Sym) (hW : W ≠ []) (hv : ∀ x ∈ W, Valid x) :
    ∃ t ≤ 2 * (3 * W.length) + 1 + W.length * (2 * (3 * W.length) + 9) + (W.length + 1),
      ∃ c, exec (TM0.step decoder) t (TM0.init ((ExplIface.wordBits W).map rawCell)) = some c ∧
        TM0.step decoder c = none ∧ c.Tape.right₀ = ListBlank.mk W := by
  have hQ : ExplIface.wordBits W ≠ [] := by
    intro h
    have := cells_length W
    simp [cells, h] at this
    exact hW this
  have hQlen : (ExplIface.wordBits W).length = 3 * W.length := by
    have := cells_length W; simpa [cells] using this
  have hc := convert (ExplIface.wordBits W) [] (by simpa using hQ)
  simp only [List.map_nil, List.nil_append, List.length_nil] at hc
  obtain ⟨t, ht, hl⟩ := loop W [] (by simp) hv
  simp only [List.nil_append, List.append_nil] at hl
  have hf := finish W hW hv
  refine ⟨2 * (ExplIface.wordBits W).length + 1 + t + (W.length + 1), ?_, ⟨.done, tapeAt W 0⟩,
    ?_, ?_, ?_⟩
  · simp only [List.length_nil, Nat.zero_add] at ht
    rw [hQlen]; omega
  · have hi : (TM0.init ((ExplIface.wordBits W).map rawCell) : DCfg) =
        ⟨.c0, tapeAt ((ExplIface.wordBits W).map rawCell) 0⟩ := by
      simp [TM0.init, tapeAt_mk₁]; rfl
    rw [hi]
    refine exec_trans (exec_trans hc ?_) hf
    simpa [cells] using hl
  · simp [TM0.step, decoder]
  · exact tapeAt_zero_right₀ W

/-! ## Alphabet embedding of the Fin 4 machine. -/

def ι4 : PointedMap (Fin 4) Sym := ⟨Fin.castLE (by norm_num), rfl⟩
def π4 : PointedMap Sym (Fin 4) := ⟨fun x => if h : x.val < 4 then ⟨x.val, h⟩ else 0, rfl⟩

lemma π4_ι4 : Function.RightInverse ι4 π4 := by
  intro x; fin_cases x <;> rfl

section Embed
variable {Λ : Type} [Inhabited Λ]

def embedM (G : TM0.Machine (Fin 4) Λ) : TM0.Machine Sym Λ := G.map ι4 π4 id id

lemma embed_step (G : TM0.Machine (Fin 4) Λ) (c : TM0.Cfg (Fin 4) Λ) :
    TM0.step (embedM G) (c.map ι4 id) = (TM0.step G c).map (TM0.Cfg.map ι4 id) :=
  (TM0.Machine.map_step G ι4 π4 id id (S := Set.univ) π4_ι4 (fun _ _ => rfl) c trivial).symm

lemma embed_exec (G : TM0.Machine (Fin 4) Λ) : ∀ (t : ℕ) (c d : TM0.Cfg (Fin 4) Λ),
    exec (TM0.step G) t c = some d → exec (TM0.step (embedM G)) t (c.map ι4 id) = some (d.map ι4 id) := by
  intro t
  induction t with
  | zero => intro c d h; simp [exec] at h ⊢; rw [h]
  | succ t ih =>
    intro c d h
    simp only [exec] at h
    cases hs : TM0.step G c with
    | none => rw [hs] at h; simp at h
    | some c' =>
      rw [hs, Option.bind_some] at h
      exact exec_succ_of (by rw [embed_step, hs]; rfl) (ih c' d h)

lemma embed_init (l : List (Fin 4)) :
    (TM0.init l : TM0.Cfg (Fin 4) Λ).map ι4 id = TM0.init (l.map ι4) := by
  simp [TM0.init, TM0.Cfg.map, Tape.map_mk₁]

end Embed

/-! ## Sequencing two machines (OAI's `Link.machine`, one glue step). -/

section Link
open OAI.RationalHitting.TMTime.Link
variable {Γ Λ Δ : Type} [Inhabited Γ] [Inhabited Λ] [Inhabited Δ]
attribute [local instance] OAI.RationalHitting.TMTime.Link.sumInhabited

lemma link_step_left (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ)
    {a b : TM0.Cfg Γ Λ} (h : TM0.step F a = some b) :
    TM0.step (machine F G) (left a) = some (left b) := by
  rcases a with ⟨q, T⟩
  simp only [TM0.step] at h
  cases he : F q T.head with
  | none => simp [he] at h
  | some qr =>
    rcases qr with ⟨r, s⟩
    simp only [he, Option.map_some, Option.some.injEq] at h
    subst b
    cases s <;> simp [TM0.step, machine, left, he]

lemma link_switch (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ)
    {a : TM0.Cfg Γ Λ} (h : TM0.step F a = none) :
    TM0.step (machine F G) (left a) = some (right (⟨default, a.Tape⟩ : TM0.Cfg Γ Δ)) := by
  have he : F a.q a.Tape.head = none := Option.map_eq_none_iff.mp h
  simp [TM0.step, machine, left, right, he]

lemma link_step_right (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ) (a : TM0.Cfg Γ Δ) :
    TM0.step (machine F G) (right a) = (TM0.step G a).map right := by
  rcases a with ⟨q, T⟩
  simp only [TM0.step, machine, right, Option.map_map]
  congr 1

lemma link_run_left (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ)
    (t : ℕ) {a b : TM0.Cfg Γ Λ} (h : exec (TM0.step F) t a = some b) :
    exec (TM0.step (machine F G)) t (left a) = some (left b) := by
  induction t generalizing a with
  | zero =>
    simp only [exec, Option.some.injEq] at h ⊢; rw [h]
  | succ t ih =>
    obtain ⟨c, hc, hr⟩ := Option.bind_eq_some_iff.mp h
    simp only [exec, link_step_left F G hc, Option.bind_some]
    exact ih hr

lemma link_run_right (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ)
    (t : ℕ) (a : TM0.Cfg Γ Δ) :
    exec (TM0.step (machine F G)) t (right a) = (exec (TM0.step G) t a).map right := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    simp only [exec, link_step_right]
    cases TM0.step G a <;> simp [ih]

lemma link_left_init (l : List Γ) :
    (left (TM0.init l : TM0.Cfg Γ Λ) : TM0.Cfg Γ (Sum Λ Δ)) = TM0.init l := rfl

end Link

/-! ## Finite-state compression (OAI's `FiniteStates.machine`). -/

section Finite
open OAI.RationalHitting.TMTime.FiniteStates
variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Λ]

lemma fs_decode_encode (S : Finset Λ) (q : Λ) (hq : q ∈ S) :
    stateDecode S (stateEncode S q) = q := by
  by_cases h : q = default
  · simp [stateEncode, stateDecode, h]
  · simp [stateEncode, stateDecode, h, hq]

lemma fs_step [Fintype Λ] (M : TM0.Machine Γ Λ) (a : TM0.Cfg Γ Λ) :
    TM0.step (machine M Finset.univ) (cfg Finset.univ a) = (TM0.step M a).map (cfg Finset.univ) := by
  rcases a with ⟨q, T⟩
  simp only [TM0.step, machine, cfg, fs_decode_encode Finset.univ q (Finset.mem_univ _),
    Option.map_map]
  rfl

lemma fs_exec [Fintype Λ] (M : TM0.Machine Γ Λ) : ∀ (t : ℕ) (a b : TM0.Cfg Γ Λ),
    exec (TM0.step M) t a = some b →
      exec (TM0.step (machine M Finset.univ)) t (cfg Finset.univ a) = some (cfg Finset.univ b) := by
  intro t
  induction t with
  | zero => intro a b h; simp [exec] at h ⊢; rw [h]
  | succ t ih =>
    intro a b h
    cases he : TM0.step M a with
    | none => simp [exec, he] at h
    | some c =>
      have hr : exec (TM0.step M) t c = some b := by simpa [exec, he] using h
      simp only [exec, fs_step, he, Option.map_some, Option.bind_some]
      exact ih c b hr

end Finite

/-! ## From `exec` to `runMachine`. -/

lemma runMachine_of_exec {k : ℕ} (M : TM0.Machine Sym (Fin (k + 1))) (l : List Sym) :
    ∀ (t : ℕ) (c : TM0.Cfg Sym (Fin (k + 1))), exec (TM0.step M) t (TM0.init l) = some c →
      ExplicitTensorBarrier694.Explicit.runMachine M l t = c := by
  intro t
  induction t with
  | zero => intro c h; simp [exec] at h; simp [ExplicitTensorBarrier694.Explicit.runMachine, h]
  | succ t ih =>
    intro c h
    rw [show t + 1 = t + 1 from rfl, exec_add] at h
    cases hb : exec (TM0.step M) t (TM0.init l) with
    | none => rw [hb] at h; simp at h
    | some b =>
      rw [hb, Option.bind_some] at h
      have hs : TM0.step M b = some c := by simpa [exec] using h
      simp [ExplicitTensorBarrier694.Explicit.runMachine, ih b hb, hs]

/-! ## The output word: validity and length. -/

open ExplicitTensorBarrier694.Explicit in
lemma binary_mem (n : ℕ) (x : Sym) (hx : x ∈ binary n) : x = 1 ∨ x = 2 := by
  simp only [binary, List.mem_map] at hx
  obtain ⟨b, _, rfl⟩ := hx
  by_cases h : b = 0 <;> simp [h]

open ExplicitTensorBarrier694.Explicit in
lemma integerWord_valid (z : ℤ) : ∀ x ∈ integerWord z, Valid x := by
  intro x hx
  simp only [integerWord, List.mem_append, List.mem_singleton] at hx
  rcases hx with (hx | hx) | hx
  · subst hx; by_cases h : z < 0 <;> simp [h, Valid] <;> decide
  · rcases binary_mem _ x hx with rfl | rfl <;> decide
  · subst hx; decide

open ExplicitTensorBarrier694.Explicit in
lemma tensorWord_valid {n : ℕ} (T : Fin n → Fin n → Fin n → ℤ) : ∀ x ∈ tensorWord T, Valid x := by
  intro x hx
  simp only [tensorWord, List.mem_flatMap] at hx
  obtain ⟨_, _, _, _, _, _, hx⟩ := hx
  exact integerWord_valid _ x hx

open ExplicitTensorBarrier694.Explicit in
lemma tensorWord_ne_nil {n : ℕ} (hn : 0 < n) (T : Fin n → Fin n → Fin n → ℤ) : tensorWord T ≠ [] := by
  intro h
  have : integerWord (T ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩) = [] := by
    simp only [tensorWord, List.flatMap_eq_nil_iff, List.mem_finRange, forall_const] at h
    exact h _ _ _
  simp [integerWord] at this

lemma length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (B : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    nlinarith

open ExplicitTensorBarrier694.Explicit in
lemma binary_length_le (x k : ℕ) (hx : x < 2 ^ k) : (binary x).length ≤ k + 1 := by
  unfold binary
  split_ifs with h
  · simp
  · simp only [List.length_map, List.length_reverse]
    have := (Nat.digits_length_le_iff (b := 2) (k := k) (by norm_num) x).mpr hx
    omega

open ExplicitTensorBarrier694.Explicit in
lemma entry_natAbs_lt (n : ℕ) (a b c : Fin n) :
    (explicitFamily n a b c).natAbs < 2 ^ (3 * n * n) := by
  have hpos : 0 < 2 ^ (3 * n * n) := by positivity
  unfold explicitFamily blockEntry
  split_ifs with h1 h2
  · rw [Int.natAbs_pow]
    simp only [Int.reduceAbs]
    apply Nat.pow_lt_pow_right (by norm_num)
    set e := fourthRoot n
    have ha : a.val % e ^ 2 < n := lt_of_le_of_lt (Nat.mod_le _ _) a.isLt
    have hs : b.val / e + b.val % e + c.val % e < 3 * n := by
      have := Nat.div_le_self b.val e
      have := Nat.mod_le b.val e
      have := Nat.mod_le c.val e
      have := b.isLt; have := c.isLt
      omega
    calc a.val % e ^ 2 * (b.val / e + b.val % e + c.val % e) < n * (3 * n) :=
          Nat.mul_lt_mul_of_lt_of_le ha hs.le (by omega)
      _ = 3 * n * n := by ring
  · simpa using hpos
  · simpa using hpos

open ExplicitTensorBarrier694.Explicit in
lemma tensorWord_length_le (n : ℕ) :
    (tensorWord (explicitFamily n)).length ≤ n ^ 3 * (3 * n * n + 3) := by
  unfold tensorWord
  have hB : ∀ i j k : Fin n, (integerWord (explicitFamily n i j k)).length ≤ 3 * n * n + 3 := by
    intro i j k
    have := binary_length_le _ _ (entry_natAbs_lt n i j k)
    simp [integerWord]; omega
  calc _ ≤ (List.finRange n).length * (n * (n * (3 * n * n + 3))) := by
        apply length_flatMap_le; intro i _
        calc _ ≤ (List.finRange n).length * (n * (3 * n * n + 3)) := by
              apply length_flatMap_le; intro j _
              calc _ ≤ (List.finRange n).length * (3 * n * n + 3) := by
                    apply length_flatMap_le; intro k _; exact hB i j k
                _ = n * (3 * n * n + 3) := by simp
          _ = n * (n * (3 * n * n + 3)) := by simp
    _ = n ^ 3 * (3 * n * n + 3) := by simp; ring

/-! ## Assembly. -/

open ExplicitTensorBarrier694.Explicit in
lemma binary4_map (n : ℕ) : (ExplIface.binary4 n).map ι4 = binary n := by
  simp only [ExplIface.binary4, binary, List.map_map]
  congr 1; funext b
  simp only [Function.comp_apply]
  split_ifs <;> rfl

lemma raw4_map (l : List Bool) : (l.map ExplIface.raw4).map ι4 = l.map rawCell := by
  simp only [List.map_map]; congr 1; funext b; cases b <;> rfl

lemma time_arith (u C d tD L n : ℕ) (hu : u ≤ C * (n + 1) ^ d)
    (htD : tD ≤ 2 * (3 * L) + 1 + L * (2 * (3 * L) + 9) + (L + 1))
    (hL : L ≤ n ^ 3 * (3 * n * n + 3)) :
    u + 1 + tD ≤ (C + 2000) * (n + 1) ^ (d + 10) := by
  have hN : n ^ 3 * (3 * n * n + 3) ≤ 6 * (n + 1) ^ 5 := by
    have h1 : n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : 3 * n * n + 3 ≤ 6 * (n + 1) ^ 2 := by nlinarith
    calc n ^ 3 * (3 * n * n + 3) ≤ (n + 1) ^ 3 * (6 * (n + 1) ^ 2) := Nat.mul_le_mul h1 h2
      _ = 6 * (n + 1) ^ 5 := by ring
  set P := (n + 1) ^ 5 with hP
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hL' : L ≤ 6 * P := hL.trans hN
  have htD' : tD ≤ 900 * (P * P) := by nlinarith
  have hPP : P * P = (n + 1) ^ 10 := by rw [hP, ← pow_add]
  have h10 : (n + 1) ^ 10 ≤ (n + 1) ^ (d + 10) := Nat.pow_le_pow_right (by omega) (by omega)
  have hd : (n + 1) ^ d ≤ (n + 1) ^ (d + 10) := Nat.pow_le_pow_right (by omega) (by omega)
  have hu' : u ≤ C * (n + 1) ^ (d + 10) := hu.trans (Nat.mul_le_mul_left C hd)
  rw [hPP] at htD'
  have h1 : 1 ≤ (n + 1) ^ (d + 10) := Nat.one_le_pow _ _ (by omega)
  nlinarith

open OAI.RationalHitting.TMTime.Link in
open ExplicitTensorBarrier694.Explicit in
theorem explicit_of_fin4 (h : ExplIface.Fin4Machine) : PolynomialTimeExplicit explicitFamily := by
  classical
  obtain ⟨m, G, C, d, hG⟩ := h
  letI : Inhabited (Sum (Fin (m + 1)) DS) := OAI.RationalHitting.TMTime.Link.sumInhabited
  let M0 : TM0.Machine Sym (Sum (Fin (m + 1)) DS) := machine (embedM G) decoder
  let M := OAI.RationalHitting.TMTime.FiniteStates.machine M0 Finset.univ
  refine ⟨Fintype.card (Finset.univ : Finset (Sum (Fin (m + 1)) DS)), M, C + 2000, d + 10,
    by omega, ?_⟩
  intro n hn
  obtain ⟨u, hu, a, ha, hstop, htape⟩ := hG n hn
  set W := tensorWord (explicitFamily n) with hWdef
  obtain ⟨tD, htD, c, hc, hcstop, hcR⟩ :=
    decode_run W (tensorWord_ne_nil hn _) (tensorWord_valid _)
  -- run of the embedded first machine
  have h1 : exec (TM0.step M0) u (TM0.init (binary n)) = some (left (a.map ι4 id)) := by
    have := link_run_left (embedM G) decoder u (embed_exec G u _ _ ha)
    rw [embed_init, binary4_map] at this
    exact this
  have hstop' : TM0.step (embedM G) (a.map ι4 id) = none := by
    rw [embed_step, hstop]; rfl
  have htape' : (a.map ι4 id).Tape = Tape.mk₁ ((ExplIface.wordBits W).map rawCell) := by
    show a.Tape.map ι4 = _
    rw [htape, Tape.map_mk₁, raw4_map]; rfl
  have h2 : TM0.step M0 (left (a.map ι4 id)) =
      some (right (TM0.init ((ExplIface.wordBits W).map rawCell))) := by
    rw [link_switch _ _ hstop', htape']; rfl
  have h3 : exec (TM0.step M0) tD (right (TM0.init ((ExplIface.wordBits W).map rawCell))) =
      some (right c) := by
    rw [link_run_right, hc]; rfl
  have hall : exec (TM0.step M0) (u + 1 + tD) (TM0.init (binary n)) = some (right c) :=
    exec_trans (exec_trans h1 (exec_one h2)) h3
  have hstopM0 : TM0.step M0 (right c) = none := by
    rw [link_step_right, hcstop]; rfl
  have hallM := fs_exec M0 _ _ _ hall
  rw [OAI.RationalHitting.TMTime.FiniteStates.cfg_init] at hallM
  have hrun := runMachine_of_exec M (binary n) _ _ hallM
  refine ⟨u + 1 + tD, time_arith u C d tD W.length n hu htD (tensorWord_length_le n), ?_, ?_⟩
  · rw [hrun, fs_step, hstopM0]; rfl
  · rw [hrun]; exact hcR

end ExplC


theorem solution : ExplicitTensorBarrier694.Explicit.PolynomialTimeExplicit ExplicitTensorBarrier694.Explicit.explicitFamily :=
  ExplC.explicit_of_fin4 (ExplB.fin4Machine ExplA.wordPoly)
