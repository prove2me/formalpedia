-- Prove2me | solution 1 for ProportionalTSP.Exact.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:30:02.734913+00:00
-- url     : https://prove2.me/submissions/16830f32-2283-4401-bd5c-61507c7c1de7

import Definitions.hex_fd.hex_a9.Def_ProportionalTSP_Exact_RAM
import Definitions.hex_50.hex_63.Def_ProportionalTSP_Exact_Symbolic
import Mathlib.Combinatorics.Colex
section
namespace PTSP
open ProportionalTSP.Exact
def arrAddr (A i : ℕ) : ℕ := 1024 + 64 * i + A
structure HState where
  nat : ℕ → ℕ
  reg : ℕ → ℝ
  wt : ℕ → ℕ
  out : List ℕ
  clk : ℕ
structure Ctx where
  I : RAM.Input ℝ
  M : ℕ
  W : ℕ
namespace HState
def setN (σ : HState) (x v : ℕ) : HState := { σ with nat := Function.update σ.nat x v }
def setR (σ : HState) (x : ℕ) (v : ℝ) (w : ℕ) : HState :=
  { σ with reg := Function.update σ.reg x v, wt := Function.update σ.wt x w }
def tick (σ : HState) : HState := { σ with clk := σ.clk + 1 }
def arr (σ : HState) (A i : ℕ) : ℕ := σ.nat (arrAddr A i)
def init : HState := ⟨fun _ => 0, fun _ => 0, fun _ => 0, [], 0⟩
end HState
inductive Cond where
  | nle (a b : ℕ)
  | nlt (a b : ℕ)
  | rle (a b : ℕ)
  | rlt (a b : ℕ)
namespace Cond
def eval : Cond → HState → Prop
  | nle a b, σ => σ.nat a ≤ σ.nat b
  | nlt a b, σ => σ.nat a < σ.nat b
  | rle a b, σ => σ.reg a ≤ σ.reg b
  | rlt a b, σ => σ.reg a < σ.reg b
def wf : Cond → Prop
  | nle a b | nlt a b | rle a b | rlt a b => a < 1000 ∧ b < 1000
noncomputable instance (c : Cond) (σ : HState) : Decidable (c.eval σ) := by
  cases c <;> simp only [eval] <;> infer_instance
end Cond
inductive Stmt where
  | skip
  | nconst (x v : ℕ)
  | nadd (x y z : ℕ)
  | naddi (x y c : ℕ)   
  | nsub (x y z : ℕ)    
  | nsubi (x y c : ℕ)   
  | nhalf (x y : ℕ)
  | ncopy (x y : ℕ)
  | nget (x A i : ℕ)    
  | nset (A i y : ℕ)    
  | nin (x i : ℕ)       
  | rzero (x : ℕ)
  | radd (x y z : ℕ)
  | rcopy (x y : ℕ)
  | rin (x i : ℕ)       
  | emit (x : ℕ)
  | seq (s t : Stmt)
  | ite (c : Cond) (s t : Stmt)
  | loop (c : Cond) (s : Stmt)
open HState
inductive Exec (ctx : Ctx) : Stmt → HState → HState → Prop
  | skip (σ) : Exec ctx .skip σ σ
  | nconst (σ x v) (hx : x < 1000) (hv : v ≤ ctx.M) :
      Exec ctx (.nconst x v) σ (σ.setN x v).tick
  | nadd (σ x y z) (hx : x < 1000) (hy : y < 1000) (hz : z < 1000)
      (hb : σ.nat y + σ.nat z ≤ ctx.M) :
      Exec ctx (.nadd x y z) σ (σ.setN x (σ.nat y + σ.nat z)).tick
  | naddi (σ x y c) (hx : x < 1000) (hy : y < 1000) (hb : σ.nat y + c ≤ ctx.M) :
      Exec ctx (.naddi x y c) σ (σ.setN x (σ.nat y + c)).tick
  | nsub (σ x y z) (hx : x < 1000) (hy : y < 1000) (hz : z < 1000) :
      Exec ctx (.nsub x y z) σ (σ.setN x (σ.nat y - σ.nat z)).tick
  | nsubi (σ x y c) (hx : x < 1000) (hy : y < 1000) (hc : c ≤ ctx.M) :
      Exec ctx (.nsubi x y c) σ (σ.setN x (σ.nat y - c)).tick
  | nhalf (σ x y) (hx : x < 1000) (hy : y < 1000) :
      Exec ctx (.nhalf x y) σ (σ.setN x (σ.nat y / 2)).tick
  | ncopy (σ x y) (hx : x < 1000) (hy : y < 1000) :
      Exec ctx (.ncopy x y) σ (σ.setN x (σ.nat y)).tick
  | nget (σ x A i) (hx : x < 1000) (hA : A < 64) (hi : i < 1000) :
      Exec ctx (.nget x A i) σ (σ.setN x (σ.arr A (σ.nat i))).tick
  | nset (σ A i y) (hA : A < 64) (hi : i < 1000) (hy : y < 1000) :
      Exec ctx (.nset A i y) σ (σ.setN (arrAddr A (σ.nat i)) (σ.nat y)).tick
  | nin (σ x i) (hx : x < 1000) (hi : i < 1000)
      (hb : ctx.I.naturals.getD (σ.nat i) 0 ≤ ctx.M) :
      Exec ctx (.nin x i) σ (σ.setN x (ctx.I.naturals.getD (σ.nat i) 0)).tick
  | rzero (σ x) (hx : x < 1000) : Exec ctx (.rzero x) σ (σ.setR x 0 0).tick
  | radd (σ x y z) (hx : x < 1000) (hy : y < 1000) (hz : z < 1000)
      (hb : σ.wt y + σ.wt z ≤ ctx.W) :
      Exec ctx (.radd x y z) σ (σ.setR x (σ.reg y + σ.reg z) (σ.wt y + σ.wt z)).tick
  | rcopy (σ x y) (hx : x < 1000) (hy : y < 1000) :
      Exec ctx (.rcopy x y) σ (σ.setR x (σ.reg y) (σ.wt y)).tick
  | rin (σ x i) (hx : x < 1000) (hi : i < 1000) (hW : 1 ≤ ctx.W) :
      Exec ctx (.rin x i) σ (σ.setR x (ctx.I.values.getD (σ.nat i) 0) 1).tick
  | emit (σ x) (hx : x < 1000) :
      Exec ctx (.emit x) σ { σ.tick with out := σ.nat x :: σ.out }
  | seq (σ σ₁ σ₂ s t) : Exec ctx s σ σ₁ → Exec ctx t σ₁ σ₂ → Exec ctx (.seq s t) σ σ₂
  | iteT (σ σ' c s t) (hc : c.wf) (h : c.eval σ) :
      Exec ctx s σ.tick σ' → Exec ctx (.ite c s t) σ σ'
  | iteF (σ σ' c s t) (hc : c.wf) (h : ¬ c.eval σ) :
      Exec ctx t σ.tick σ' → Exec ctx (.ite c s t) σ σ'
  | loopT (σ σ₁ σ₂ c s) (hc : c.wf) (h : c.eval σ) :
      Exec ctx s σ.tick σ₁ → Exec ctx (.loop c s) σ₁ σ₂ → Exec ctx (.loop c s) σ σ₂
  | loopF (σ c s) (hc : c.wf) (h : ¬ c.eval σ) : Exec ctx (.loop c s) σ σ.tick
def HT (ctx : Ctx) (P : HState → Prop) (s : Stmt) (Q : HState → Prop) : Prop :=
  ∀ σ, P σ → ∃ σ', Exec ctx s σ σ' ∧ Q σ'
section rules
variable {ctx : Ctx}
theorem Exec.det {s : Stmt} {σ σ₁ σ₂ : HState} (h₁ : Exec ctx s σ σ₁) (h₂ : Exec ctx s σ σ₂) :
    σ₁ = σ₂ := by
  induction h₁ generalizing σ₂ with
  | seq σ σ₁ σ₂' s t _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq _ τ₁ _ _ _ a b => cases ih₁ a; exact ih₂ b
  | iteT σ σ' c s t hc h _ ih =>
    cases h₂ with
    | iteT _ _ _ _ _ _ _ a => exact ih a
    | iteF _ _ _ _ _ _ h' _ => exact absurd h h'
  | iteF σ σ' c s t hc h _ ih =>
    cases h₂ with
    | iteT _ _ _ _ _ _ h' _ => exact absurd h' h
    | iteF _ _ _ _ _ _ _ a => exact ih a
  | loopT σ σ₁ σ₂' c s hc h _ _ ih₁ ih₂ =>
    cases h₂ with
    | loopT _ τ₁ _ _ _ _ _ a b => cases ih₁ a; exact ih₂ b
    | loopF _ _ _ _ h' => exact absurd h h'
  | loopF σ c s hc h =>
    cases h₂ with
    | loopT _ _ _ _ _ _ h' _ _ => exact absurd h' h
    | loopF => rfl
  | _ => cases h₂; rfl
theorem HT.conseq {P P' Q Q' : HState → Prop} {s : Stmt} (h : HT ctx P s Q)
    (hp : ∀ σ, P' σ → P σ) (hq : ∀ σ, Q σ → Q' σ) : HT ctx P' s Q' := by
  intro σ hσ
  obtain ⟨σ', h1, h2⟩ := h σ (hp σ hσ)
  exact ⟨σ', h1, hq σ' h2⟩
theorem HT.pre {P P' Q : HState → Prop} {s : Stmt} (h : HT ctx P s Q)
    (hp : ∀ σ, P' σ → P σ) : HT ctx P' s Q := h.conseq hp (fun _ h => h)
theorem HT.post {P Q Q' : HState → Prop} {s : Stmt} (h : HT ctx P s Q)
    (hq : ∀ σ, Q σ → Q' σ) : HT ctx P s Q' := h.conseq (fun _ h => h) hq
theorem HT.seq {P Q R : HState → Prop} {s t : Stmt} (h₁ : HT ctx P s Q) (h₂ : HT ctx Q t R) :
    HT ctx P (.seq s t) R := by
  intro σ hσ
  obtain ⟨σ₁, e₁, q₁⟩ := h₁ σ hσ
  obtain ⟨σ₂, e₂, q₂⟩ := h₂ σ₁ q₁
  exact ⟨σ₂, .seq _ _ _ _ _ e₁ e₂, q₂⟩
theorem HT.skip {P : HState → Prop} : HT ctx P .skip P := fun σ h => ⟨σ, .skip σ, h⟩
theorem HT.ite {P Q : HState → Prop} {c : Cond} {s t : Stmt} (hc : c.wf)
    (h₁ : HT ctx (fun σ => ∃ τ, P τ ∧ c.eval τ ∧ σ = τ.tick) s Q)
    (h₂ : HT ctx (fun σ => ∃ τ, P τ ∧ ¬ c.eval τ ∧ σ = τ.tick) t Q) :
    HT ctx P (.ite c s t) Q := by
  intro σ hσ
  by_cases hce : c.eval σ
  · obtain ⟨σ', e, q⟩ := h₁ σ.tick ⟨σ, hσ, hce, rfl⟩
    exact ⟨σ', .iteT _ _ _ _ _ hc hce e, q⟩
  · obtain ⟨σ', e, q⟩ := h₂ σ.tick ⟨σ, hσ, hce, rfl⟩
    exact ⟨σ', .iteF _ _ _ _ _ hc hce e, q⟩
theorem HT.loop {Inv : HState → Prop} {c : Cond} {s : Stmt} (V : HState → ℕ) (hc : c.wf)
    (hbody : ∀ τ, Inv τ → c.eval τ →
      HT ctx (fun σ => σ = τ.tick) s (fun σ => Inv σ ∧ V σ < V τ)) :
    HT ctx Inv (.loop c s) (fun σ => ∃ τ, Inv τ ∧ ¬ c.eval τ ∧ σ = τ.tick) := by
  intro σ hσ
  induction hV : V σ using Nat.strong_induction_on generalizing σ with
  | _ v ih =>
    by_cases hce : c.eval σ
    · obtain ⟨σ₁, e₁, i₁, d₁⟩ := hbody σ hσ hce σ.tick rfl
      obtain ⟨σ₂, e₂, q₂⟩ := ih (V σ₁) (hV ▸ d₁) σ₁ i₁ rfl
      exact ⟨σ₂, .loopT _ _ _ _ _ hc hce e₁ e₂, q₂⟩
    · exact ⟨σ.tick, .loopF _ _ _ hc hce, σ, hσ, hce, rfl⟩
theorem HT.nconst {Q : HState → Prop} {x v : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ v ≤ ctx.M ∧ Q (σ.setN x v).tick) (.nconst x v) Q :=
  fun σ ⟨hx, hv, hq⟩ => ⟨_, .nconst σ x v hx hv, hq⟩
theorem HT.nadd {Q : HState → Prop} {x y z : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ z < 1000 ∧ σ.nat y + σ.nat z ≤ ctx.M ∧
      Q (σ.setN x (σ.nat y + σ.nat z)).tick) (.nadd x y z) Q :=
  fun σ ⟨hx, hy, hz, hb, hq⟩ => ⟨_, .nadd σ x y z hx hy hz hb, hq⟩
theorem HT.naddi {Q : HState → Prop} {x y c : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ σ.nat y + c ≤ ctx.M ∧
      Q (σ.setN x (σ.nat y + c)).tick) (.naddi x y c) Q :=
  fun σ ⟨hx, hy, hb, hq⟩ => ⟨_, .naddi σ x y c hx hy hb, hq⟩
theorem HT.nsub {Q : HState → Prop} {x y z : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ z < 1000 ∧
      Q (σ.setN x (σ.nat y - σ.nat z)).tick) (.nsub x y z) Q :=
  fun σ ⟨hx, hy, hz, hq⟩ => ⟨_, .nsub σ x y z hx hy hz, hq⟩
theorem HT.nsubi {Q : HState → Prop} {x y c : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ c ≤ ctx.M ∧
      Q (σ.setN x (σ.nat y - c)).tick) (.nsubi x y c) Q :=
  fun σ ⟨hx, hy, hc, hq⟩ => ⟨_, .nsubi σ x y c hx hy hc, hq⟩
theorem HT.nhalf {Q : HState → Prop} {x y : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ Q (σ.setN x (σ.nat y / 2)).tick) (.nhalf x y) Q :=
  fun σ ⟨hx, hy, hq⟩ => ⟨_, .nhalf σ x y hx hy, hq⟩
theorem HT.ncopy {Q : HState → Prop} {x y : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ Q (σ.setN x (σ.nat y)).tick) (.ncopy x y) Q :=
  fun σ ⟨hx, hy, hq⟩ => ⟨_, .ncopy σ x y hx hy, hq⟩
theorem HT.nget {Q : HState → Prop} {x A i : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ A < 64 ∧ i < 1000 ∧
      Q (σ.setN x (σ.arr A (σ.nat i))).tick) (.nget x A i) Q :=
  fun σ ⟨hx, hA, hi, hq⟩ => ⟨_, .nget σ x A i hx hA hi, hq⟩
theorem HT.nset {Q : HState → Prop} {A i y : ℕ} :
    HT ctx (fun σ => A < 64 ∧ i < 1000 ∧ y < 1000 ∧
      Q (σ.setN (arrAddr A (σ.nat i)) (σ.nat y)).tick) (.nset A i y) Q :=
  fun σ ⟨hA, hi, hy, hq⟩ => ⟨_, .nset σ A i y hA hi hy, hq⟩
theorem HT.nin {Q : HState → Prop} {x i : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ i < 1000 ∧ ctx.I.naturals.getD (σ.nat i) 0 ≤ ctx.M ∧
      Q (σ.setN x (ctx.I.naturals.getD (σ.nat i) 0)).tick) (.nin x i) Q :=
  fun σ ⟨hx, hi, hb, hq⟩ => ⟨_, .nin σ x i hx hi hb, hq⟩
theorem HT.rzero {Q : HState → Prop} {x : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ Q (σ.setR x 0 0).tick) (.rzero x) Q :=
  fun σ ⟨hx, hq⟩ => ⟨_, .rzero σ x hx, hq⟩
theorem HT.radd {Q : HState → Prop} {x y z : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ z < 1000 ∧ σ.wt y + σ.wt z ≤ ctx.W ∧
      Q (σ.setR x (σ.reg y + σ.reg z) (σ.wt y + σ.wt z)).tick) (.radd x y z) Q :=
  fun σ ⟨hx, hy, hz, hb, hq⟩ => ⟨_, .radd σ x y z hx hy hz hb, hq⟩
theorem HT.rcopy {Q : HState → Prop} {x y : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ Q (σ.setR x (σ.reg y) (σ.wt y)).tick) (.rcopy x y) Q :=
  fun σ ⟨hx, hy, hq⟩ => ⟨_, .rcopy σ x y hx hy, hq⟩
theorem HT.rin {Q : HState → Prop} {x i : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ i < 1000 ∧ 1 ≤ ctx.W ∧
      Q (σ.setR x (ctx.I.values.getD (σ.nat i) 0) 1).tick) (.rin x i) Q :=
  fun σ ⟨hx, hi, hW, hq⟩ => ⟨_, .rin σ x i hx hi hW, hq⟩
theorem HT.emit {Q : HState → Prop} {x : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ Q { σ.tick with out := σ.nat x :: σ.out }) (.emit x) Q :=
  fun σ ⟨hx, hq⟩ => ⟨_, .emit σ x hx, hq⟩
end rules
section simps
@[simp] theorem setN_nat (σ : HState) (x v a : ℕ) :
    (σ.setN x v).nat a = if a = x then v else σ.nat a := by
  simp [HState.setN, Function.update_apply]
@[simp] theorem setN_reg (σ : HState) (x v : ℕ) : (σ.setN x v).reg = σ.reg := rfl
@[simp] theorem setN_wt (σ : HState) (x v : ℕ) : (σ.setN x v).wt = σ.wt := rfl
@[simp] theorem setN_out (σ : HState) (x v : ℕ) : (σ.setN x v).out = σ.out := rfl
@[simp] theorem setN_clk (σ : HState) (x v : ℕ) : (σ.setN x v).clk = σ.clk := rfl
@[simp] theorem setR_nat (σ : HState) (x : ℕ) (v : ℝ) (w : ℕ) : (σ.setR x v w).nat = σ.nat := rfl
@[simp] theorem setR_reg (σ : HState) (x : ℕ) (v : ℝ) (w a : ℕ) :
    (σ.setR x v w).reg a = if a = x then v else σ.reg a := by
  simp [HState.setR, Function.update_apply]
@[simp] theorem setR_wt (σ : HState) (x : ℕ) (v : ℝ) (w a : ℕ) :
    (σ.setR x v w).wt a = if a = x then w else σ.wt a := by
  simp [HState.setR, Function.update_apply]
@[simp] theorem setR_out (σ : HState) (x : ℕ) (v : ℝ) (w : ℕ) : (σ.setR x v w).out = σ.out := rfl
@[simp] theorem setR_clk (σ : HState) (x : ℕ) (v : ℝ) (w : ℕ) : (σ.setR x v w).clk = σ.clk := rfl
@[simp] theorem tick_nat (σ : HState) : σ.tick.nat = σ.nat := rfl
@[simp] theorem tick_reg (σ : HState) : σ.tick.reg = σ.reg := rfl
@[simp] theorem tick_wt (σ : HState) : σ.tick.wt = σ.wt := rfl
@[simp] theorem tick_out (σ : HState) : σ.tick.out = σ.out := rfl
@[simp] theorem tick_clk (σ : HState) : σ.tick.clk = σ.clk + 1 := rfl
@[simp] theorem arr_def (σ : HState) (A i : ℕ) : σ.arr A i = σ.nat (arrAddr A i) := rfl
theorem arrAddr_ne_var {A i x : ℕ} (hx : x < 1024) : arrAddr A i ≠ x := by
  unfold arrAddr; omega
theorem arrAddr_inj {A i A' i' : ℕ} (hA : A < 64) (hA' : A' < 64) :
    arrAddr A i = arrAddr A' i' ↔ A = A' ∧ i = i' := by
  unfold arrAddr; omega
end simps
end PTSP

end
section
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
def Mb (n : ℕ) : ℕ := 2 ^ (8 * (n + 4) ^ 2)
def Wb (n : ℕ) : ℕ := 4 * n + 16
def ctxOf {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) : Ctx :=
  ⟨graphInput G w, Mb n, Wb n⟩
def pf (n : ℕ) : ℕ := 2 ^ 30 * (n + 1) ^ 12
def InArr (A a : ℕ) : Prop := ∃ i, a = arrAddr A i
def Frame (S : ℕ → Prop) (σ σ' : HState) : Prop := ∀ a, ¬ S a → σ'.nat a = σ.nat a
def ZeroArr (σ : HState) (A : ℕ) : Prop := ∀ i, σ.arr A i = 0
def Writes (lo hi : ℕ) (As : List ℕ) (a : ℕ) : Prop :=
  (lo ≤ a ∧ a < hi) ∨ ∃ A ∈ As, InArr A a
def code {n : ℕ} (U : Finset (Fin n)) : ℕ := ∑ v ∈ U, 2 ^ (v : ℕ)
def IsMIS {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) : Prop :=
  Independent G R ∧ ∀ S : Finset (Fin n), Independent G S → S.card ≤ R.card
def rSet {n : ℕ} (σ : HState) : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => σ.arr 1 v = 1)
def Post1 {n : ℕ} (G : SimpleGraph (Fin n)) (σ : HState) : Prop :=
  σ.nat 0 = n ∧ σ.out = [] ∧
  (∀ v, σ.arr 1 v ≤ 1) ∧ (∀ v, n ≤ v → σ.arr 1 v = 0) ∧
  IsMIS G (rSet σ) ∧ σ.nat 1 = (rSet (n := n) σ).card ∧
  (∀ A, A < 64 → (A = 2 ∨ A = 3 ∨ A = 4 ∨ 10 ≤ A) → ZeroArr σ A)
def Enc {n m k : ℕ} (σ : HState) (ρ : Vertex m k ≃ Fin n) : Prop :=
  σ.nat 0 = n ∧ σ.nat 1 = k ∧ σ.nat 2 = m ∧
  (∀ l : Fin m, σ.arr 3 l = ρ (.inl l)) ∧ (∀ r : Fin k, σ.arr 2 r = ρ (.inr r)) ∧
  (∀ l : Fin m, σ.arr 4 (ρ (.inl l)) = l) ∧ (∀ r : Fin k, σ.arr 4 (ρ (.inr r)) = r)
def Post2 {n : ℕ} (G : SimpleGraph (Fin n)) (σ : HState) : Prop :=
  ∃ (m k : ℕ) (ρ : Vertex m k ≃ Fin n), Enc σ ρ ∧
    IsMIS G (Finset.univ.image (fun r : Fin k => ρ (.inr r))) ∧
    σ.out.reverse = k :: (List.finRange k).map (fun r => (ρ (.inr r) : ℕ)) ∧
    (∀ A, A < 64 → 10 ≤ A → ZeroArr σ A)
def G' {n m k : ℕ} (G : SimpleGraph (Fin n)) (ρ : Vertex m k ≃ Fin n) : SimpleGraph (Vertex m k) :=
  G.comap ρ
def w' {n m k : ℕ} (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n) : Sym2 (Vertex m k) → ℝ :=
  fun e => w (e.map ρ)
def symCross {n m k : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n) :
    Fin m → Fin k → SymbolicCost :=
  cross (symbolicCosts (G' G ρ) (w' w ρ))
def Canon {n m k : ℕ} [NeZero m] (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n) (d : Load m) : Assignment m k :=
  canonicalBy lexLE (symCross G w ρ) d
def loadCode {m : ℕ} (d : Load m) : ℕ := ∑ l : Fin m, d l * 4 ^ (l : ℕ)
def FeasBal {m : ℕ} (k : ℕ) (d : Load m) : Prop := (∑ l, d l = k) ∧ ∀ l, d l ≤ 2
section family
variable {m k : ℕ} [NeZero m] [NeZero k] (Ad : Load m → Assignment m k)
def inJ (d : Load m) (j : Fin m) : Prop := firstPositive d < j ∧ d j ≤ 1
def rootList (d : Load m) : List (Fin m) := (List.finRange m).filter (fun l => ¬ inJ d l)
def dj (d : Load m) (j : Fin m) : Load m := plusUnit (removeFirst d) j
def rj (d : Load m) (j : Fin m) : Fin k := newVertex (Ad d) (Ad (dj d j)) j
def par (d : Load m) (j : Fin m) : Fin m := Ad d (rj Ad d j)
def climb (d : Load m) : ℕ → Fin m → Fin m × Bool
  | 0, l => (l, false)
  | t + 1, l => let p := climb d t l
      if inJ d p.1 then (par Ad d p.1, !p.2) else p
def color (d : Load m) (mask : ℕ) (l : Fin m) : Bool :=
  let p := climb Ad d m l
  xor (Nat.testBit mask ((rootList d).idxOf p.1)) p.2
def genSet (d : Load m) (mask : ℕ) : Finset (Vertex m k) :=
  Finset.univ.filter (fun v => match v with
    | .inl l => color Ad d mask l = true
    | .inr r => color Ad d mask (Ad d r) = true)
def balLoads (m k : ℕ) : Finset (Fin m → Fin 3) :=
  Finset.univ.filter (fun e => ∑ l, (e l : ℕ) = k)
def toLoad {m : ℕ} (e : Fin m → Fin 3) : Load m := fun l => (e l : ℕ)
def family : Finset (Finset (Vertex m k)) :=
  (balLoads m k).biUnion (fun e =>
    (Finset.range (2 ^ (rootList (toLoad e)).length)).image (genSet Ad (toLoad e)))
def famBound (m k : ℕ) [NeZero m] : ℕ :=
  ∑ e ∈ balLoads m k, 2 ^ (rootList (toLoad e)).length
end family
def TabCell (a : ℕ) : Prop := a < 10 ∨ (300 ≤ a ∧ a < 400) ∨ ∃ A, 10 ≤ A ∧ A < 15 ∧ InArr A a
def btCost (n : ℕ) : ℕ := 2 ^ 20 * (n + 1) ^ 8
def Post3 {n m k : ℕ} [NeZero m] (ctx : Ctx) (bt : Stmt) (G : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n) (σ : HState) : Prop :=
  ∀ d : Load m, FeasBal k d → ∀ σ₁ : HState, (∀ a, TabCell a → σ₁.nat a = σ.nat a) →
    σ₁.nat 400 = loadCode d →
    ∃ σ₂, Exec ctx bt σ₁ σ₂ ∧ (∀ r : Fin k, σ₂.arr 15 r = Canon G w ρ d r) ∧
      Frame (Writes 400 450 [15]) σ₁ σ₂ ∧ σ₂.out = σ₁.out ∧ σ₂.clk ≤ σ₁.clk + btCost n
def famN {n m k : ℕ} [NeZero m] [NeZero k] (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n) : Finset (Finset (Fin n)) :=
  (family (Canon G w ρ)).image (fun U => U.map ρ.toEmbedding)
def Post4 {n m k : ℕ} [NeZero m] [NeZero k] (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n) (σ : HState) : Prop :=
  (∀ c, σ.arr 16 c ≤ 1) ∧
  (∀ U : Finset (Fin n), σ.arr 16 (code U) = 1 ↔ U ∈ famN G w ρ) ∧
  (∀ c, 2 ^ n ≤ c → σ.arr 16 c = 0) ∧
  σ.nat 450 = (famN G w ρ).card ∧
  ((List.range (famN G w ρ).card).map (fun i => σ.arr 17 i)).Nodup ∧
  (∀ i < (famN G w ρ).card, ∃ U ∈ famN G w ρ, σ.arr 17 i = code U)
def IsTourList {n : ℕ} (G : SimpleGraph (Fin n)) (xs : List (Fin n)) : Prop :=
  3 ≤ xs.length ∧ xs.Nodup ∧ xs.toFinset = Finset.univ ∧ ∀ e ∈ cycleEdges xs, e ∈ G.edgeSet
def Admissible {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Finset (Fin n))) (s : Fin n)
    (xs : List (Fin n)) : Prop :=
  IsTourList G xs ∧ xs.head? = some s ∧
  ∃ bl : List ℕ, (∀ b ∈ bl, 1 ≤ b ∧ b ≤ 3) ∧ 1 + bl.sum = xs.length ∧
    ∀ j, 1 ≤ j → j ≤ bl.length → (xs.take (1 + (bl.take j).sum)).toFinset ∈ F
def DPAnswer {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (F : Finset (Finset (Fin n))) (s : Fin n) (ans : List ℕ) : Prop :=
  (ans = [0] ∧ ∀ xs, ¬ Admissible G F s xs) ∨
  ∃ xs : List (Fin n), ans = 1 :: xs.map Fin.val ∧ IsTourList G xs ∧
    ∀ ys, Admissible G F s ys → tourCost w (cycleEdges xs) ≤ tourCost w (cycleEdges ys)
end
end PTSP

end
section

end
section
namespace PTSP.C
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
theorem lexLE_total (x y : SymbolicCost) : lexLE x y ∨ lexLE y x := by
  unfold lexLE
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy x.2.1 y.2.1 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h, Or.inl h2⟩)
    · rcases le_total x.2.2 y.2.2 with h3 | h3
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h2, h3⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨h2.symm, h3⟩⟩)
    · exact Or.inr (Or.inr ⟨h.symm, Or.inl h2⟩)
  · exact Or.inr (Or.inl h)
theorem lexLE_antisymm {x y : SymbolicCost} (h1 : lexLE x y) (h2 : lexLE y x) : x = y := by
  unfold lexLE at h1 h2
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := y
  simp only at h1 h2
  rcases h1 with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · rcases h2 with h' | ⟨h', _⟩ <;> omega
  · rcases h2 with h' | ⟨_, h' | ⟨h', _⟩⟩
    · omega
    · linarith
    · linarith
  · rcases h2 with h' | ⟨_, h' | ⟨_, h'⟩⟩
    · omega
    · linarith
    · have : c = c' := le_antisymm h h'
      subst this; rfl
theorem lexLE_iff_sub (x y : SymbolicCost) : lexLE x y ↔ lexLE 0 (y - x) := by
  unfold lexLE
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro (h | ⟨h, h' | ⟨h', h''⟩⟩)
    · left; linarith
    · right; refine ⟨by linarith, Or.inl (by linarith)⟩
    · right; refine ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
  · rintro (h | ⟨h, h' | ⟨h', h''⟩⟩)
    · left; linarith
    · right; refine ⟨by linarith, Or.inl (by linarith)⟩
    · right; refine ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
theorem argminList_fold {X K : Type} (le : K → K → Prop) [DecidableRel le]
    (htot : ∀ a b, le a b ∨ le b a) (htrans : ∀ a b c, le a b → le b c → le a c)
    (cost : X → K) : ∀ (xs ys : List X) (best : Option X),
    (best = none → ys = []) →
    (∀ y, best = some y → y ∈ ys ∧ ∀ x ∈ ys, le (cost y) (cost x)) →
    let r := xs.foldl (fun best x => match best with
      | none => some x
      | some y => if le (cost y) (cost x) then some y else some x) best
    (r = none → ys ++ xs = []) ∧ ∀ y, r = some y → y ∈ ys ++ xs ∧ ∀ x ∈ ys ++ xs, le (cost y) (cost x)
  | [], ys, best, h1, h2 => by simpa using ⟨h1, h2⟩
  | x :: xs, ys, best, h1, h2 => by
    simp only [List.foldl_cons]
    have key := argminList_fold le htot htrans cost xs (ys ++ [x])
    have e : ys ++ x :: xs = ys ++ [x] ++ xs := by simp
    rw [e]
    apply key
    · intro h; cases best <;> simp at h
      split_ifs at h
    · intro y hy
      cases best with
      | none =>
        have hyx : y = x := by simpa using hy.symm
        subst hyx
        rw [h1 rfl]; simp
        rcases htot (cost y) (cost y) with h | h <;> exact h
      | some b =>
        obtain ⟨hb1, hb2⟩ := h2 b rfl
        simp only at hy
        split_ifs at hy with hle
        · have hyx : y = b := by simpa using hy.symm
          subst hyx
          refine ⟨by simp [hb1], ?_⟩
          intro z hz
          simp at hz
          rcases hz with hz | rfl
          · exact hb2 z hz
          · exact hle
        · have hyx : y = x := by simpa using hy.symm
          subst hyx
          have hxb : le (cost y) (cost b) := (htot (cost b) (cost y)).resolve_left hle
          refine ⟨by simp, ?_⟩
          intro z hz
          simp at hz
          rcases hz with hz | rfl
          · exact htrans _ _ _ hxb (hb2 z hz)
          · rcases htot (cost z) (cost z) with h | h <;> exact h
theorem argminList_spec {X K : Type} (le : K → K → Prop) [DecidableRel le]
    (htot : ∀ a b, le a b ∨ le b a) (htrans : ∀ a b c, le a b → le b c → le a c)
    (cost : X → K) (xs : List X) (hne : xs ≠ []) :
    ∃ y, argminList le cost xs = some y ∧ y ∈ xs ∧ ∀ x ∈ xs, le (cost y) (cost x) := by
  have := argminList_fold le htot htrans cost xs [] none (fun _ => rfl) (by simp)
  simp only [List.nil_append] at this
  unfold argminList
  cases h : xs.foldl _ none with
  | none => exact absurd (this.1 h) hne
  | some y => exact ⟨y, rfl, this.2 y h⟩
theorem argminList_congr {X K K' : Type} (le : K → K → Prop) [DecidableRel le]
    (le' : K' → K' → Prop) [DecidableRel le'] (c : X → K) (c' : X → K')
    (h : ∀ a b, le (c a) (c b) ↔ le' (c' a) (c' b)) (xs : List X) :
    argminList le c xs = argminList le' c' xs := by
  unfold argminList
  congr 1
  funext best x
  cases best with
  | none => rfl
  | some y =>
    by_cases hh : le (c y) (c x)
    · simp [hh, (h y x).mp hh]
    · have : ¬ le' (c' y) (c' x) := fun h' => hh ((h y x).mpr h')
      simp [hh, this]
theorem sum_two_pow_inj (s t : Finset ℕ) (h : ∑ i ∈ s, (2 : ℤ) ^ i = ∑ i ∈ t, (2 : ℤ) ^ i) :
    s = t := by
  apply Finset.geomSum_injective (n := 2) le_rfl
  have : ((∑ i ∈ s, 2 ^ i : ℕ) : ℤ) = ((∑ i ∈ t, 2 ^ i : ℕ) : ℤ) := by push_cast; exact h
  exact_mod_cast this
def g (m k : ℕ) (l : Fin m) (r : Fin k) : ℕ := l * (m + k) + (m + r)
theorem g_inj {m k : ℕ} {l l' : Fin m} {r r' : Fin k} (h : g m k l r = g m k l' r') :
    l = l' ∧ r = r' := by
  unfold g at h
  have hr : (m + (r : ℕ)) < m + k := by omega
  have hr' : (m + (r' : ℕ)) < m + k := by omega
  have e1 : (l * (m + k) + (m + r)) / (m + k) = l := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  have e2 : (l' * (m + k) + (m + r')) / (m + k) = l' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr', zero_add]
  have e3 : (l * (m + k) + (m + r)) % (m + k) = m + r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have e4 : (l' * (m + k) + (m + r')) % (m + k) = m + r' := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
  rw [h] at e1 e3
  exact ⟨Fin.ext (e1.symm.trans e2), Fin.ext (by omega)⟩
theorem edgeId_cross {m k : ℕ} (l : Fin m) (r : Fin k) :
    edgeId (s(Sum.inl l, Sum.inr r) : Sym2 (Vertex m k)) = g m k l r := by
  simp only [edgeId, Sym2.lift_mk, vertexIndex, g]
  rw [min_eq_left (by omega), max_eq_right (by omega)]
theorem third_sym {m k : ℕ} (G : SimpleGraph (Vertex m k)) (w : Sym2 (Vertex m k) → ℝ)
    (e : Sym2 (Vertex m k)) : (symbolicCosts G w e).2.2 = (2 : ℤ) ^ edgeId e := by
  unfold symbolicCosts; split_ifs <;> rfl
theorem third_cost {m k : ℕ} (G : SimpleGraph (Vertex m k)) (w : Sym2 (Vertex m k) → ℝ)
    (A : Assignment m k) :
    (assignmentCost (cross (symbolicCosts G w)) A).2.2 =
      ∑ i ∈ Finset.univ.image (fun r => g m k (A r) r), (2 : ℤ) ^ i := by
  unfold assignmentCost
  rw [Prod.snd_sum, Prod.snd_sum, Finset.sum_image]
  · apply Finset.sum_congr rfl; intro r _
    simp only [cross, third_sym, edgeId_cross]
  · intro r _ r' _ h; exact (g_inj h).2
theorem assign_eq_of_third {m k : ℕ} (G : SimpleGraph (Vertex m k)) (w : Sym2 (Vertex m k) → ℝ)
    (A B : Assignment m k)
    (h : (assignmentCost (cross (symbolicCosts G w)) A).2.2 =
      (assignmentCost (cross (symbolicCosts G w)) B).2.2) : A = B := by
  rw [third_cost, third_cost] at h
  have hs := sum_two_pow_inj _ _ h
  funext r
  have : g m k (A r) r ∈ Finset.univ.image (fun r => g m k (B r) r) := by
    rw [← hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
  obtain ⟨r', _, hr'⟩ := Finset.mem_image.mp this
  obtain ⟨h1, h2⟩ := g_inj hr'
  subst h2; exact h1.symm
theorem mem_assignmentList {m k : ℕ} (A : Assignment m k) : A ∈ assignmentList m k := by
  unfold assignmentList
  rw [(List.mergeSort_perm _ _).mem_iff]
  exact Finset.mem_toList.mpr (Finset.mem_univ _)
end
end PTSP.C
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
theorem canonBy_eq_of_lexmin_pf {m k : ℕ} [NeZero m] (G : SimpleGraph (Vertex m k))
    (w : Sym2 (Vertex m k) → ℝ) (d : Load m) (A : Assignment m k) (hA : load A = d)
    (hmin : ∀ B : Assignment m k, load B = d →
      lexLE (assignmentCost (cross (symbolicCosts G w)) A)
            (assignmentCost (cross (symbolicCosts G w)) B)) :
    A = canonicalBy lexLE (cross (symbolicCosts G w)) d := by
  set xs := (assignmentList m k).filter (fun B => decide (load B = d)) with hxs
  have hAx : A ∈ xs := by
    rw [hxs, List.mem_filter]; exact ⟨C.mem_assignmentList A, by simp [hA]⟩
  obtain ⟨y, hy, hyx, hymin⟩ := C.argminList_spec lexLE C.lexLE_total
    (fun a b c h1 h2 => by
      rw [C.lexLE_iff_sub] at h1 h2 ⊢
      unfold lexLE at h1 h2 ⊢
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at h1 h2 ⊢
      rcases h1 with h1 | ⟨h1, h1' | ⟨h1', h1''⟩⟩ <;>
        rcases h2 with h2 | ⟨h2, h2' | ⟨h2', h2''⟩⟩
      all_goals first
        | (left; linarith)
        | (right; exact ⟨by linarith, Or.inl (by linarith)⟩)
        | (right; exact ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩))
    (assignmentCost (cross (symbolicCosts G w))) xs (List.ne_nil_of_mem hAx)
  have hyd : load y = d := by
    rw [hxs, List.mem_filter] at hyx; simpa using hyx.2
  have hc : canonicalBy lexLE (cross (symbolicCosts G w)) d = y := by
    unfold canonicalBy; rw [← hxs, hy]; rfl
  rw [hc]
  apply C.assign_eq_of_third G w
  rw [C.lexLE_antisymm (hmin y hyd) (hymin A hAx)]
end PTSP

end
section
namespace PTSP.C
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
def rh (ε : ℝ) : SymbolicCost →+ ℝ where
  toFun := realize ε
  map_zero' := by simp [realize]
  map_add' := by
    intro x y
    simp only [realize, Prod.fst_add, Prod.snd_add]
    push_cast; ring
theorem rh_apply (ε : ℝ) (x : SymbolicCost) : rh ε x = realize ε x := rfl
theorem realize_mk (ε : ℝ) (a : ℤ) (b : ℝ) (c : ℤ) :
    realize ε (a, b, c) = (a : ℝ) + ε * b + ε ^ 2 * (c : ℝ) := rfl
theorem small_pert (b c ε : ℝ) (hε : 0 < ε) (hle : ε ≤ 1 / (1 + |b| + |c|)) :
    |ε * b + ε ^ 2 * c| < 1 := by
  have hpos : 0 < 1 + |b| + |c| := by positivity
  have h1 : ε * (1 + |b| + |c|) ≤ 1 := by rwa [le_div_iff₀ hpos] at hle
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have hε1 : ε ≤ 1 := by nlinarith
  have hsq : ε ^ 2 ≤ ε := by nlinarith
  calc |ε * b + ε ^ 2 * c| ≤ |ε * b| + |ε ^ 2 * c| := abs_add_le _ _
    _ = ε * |b| + ε ^ 2 * |c| := by
        rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_nonneg (sq_nonneg ε)]
    _ ≤ ε * |b| + ε * |c| := by nlinarith
    _ < 1 := by nlinarith
theorem sign_eps (x : SymbolicCost) : ∃ e > 0, ∀ ε, 0 < ε → ε ≤ e →
    (lexLE 0 x ↔ 0 ≤ realize ε x) ∧ (x ≠ 0 → realize ε x ≠ 0) := by
  obtain ⟨a, b, c⟩ := x
  simp only [lexLE, Prod.fst_zero, Prod.snd_zero, realize_mk]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · refine ⟨1 / (1 + |b| + |(c:ℝ)|), by positivity, fun ε hε hle => ?_⟩
    have hs := small_pert b c ε hε hle
    have ha' : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    have hneg : (a : ℝ) + ε * b + ε ^ 2 * c < 0 := by
      have := (abs_lt.mp hs).2; linarith
    refine ⟨⟨fun h => ?_, fun h => absurd h (not_le.mpr hneg)⟩, fun _ => hneg.ne⟩
    rcases h with h | ⟨h, _⟩ <;> omega
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · refine ⟨|b| / (1 + |(c:ℝ)|), div_pos (abs_pos.mpr hb.ne) (by positivity), fun ε hε hle => ?_⟩
      have hpos : (0:ℝ) < 1 + |(c:ℝ)| := by positivity
      have h1 : ε * (1 + |(c:ℝ)|) ≤ |b| := by rwa [le_div_iff₀ hpos] at hle
      have hab : |b| = -b := abs_of_neg hb
      have hc1 : -(ε * |(c:ℝ)|) ≤ ε * c := by
        have := neg_abs_le (c:ℝ); nlinarith
      have hc2 : ε * c ≤ ε * |(c:ℝ)| := by have := le_abs_self (c:ℝ); nlinarith
      have hin : b + ε * c < 0 := by nlinarith
      have hneg : ((0 : ℤ) : ℝ) + ε * b + ε ^ 2 * c < 0 := by
        have : ((0 : ℤ) : ℝ) + ε * b + ε ^ 2 * c = ε * (b + ε * c) := by push_cast; ring
        rw [this]; exact mul_neg_of_pos_of_neg hε hin
      refine ⟨⟨fun h => ?_, fun h => absurd h (not_le.mpr hneg)⟩, fun _ => hneg.ne⟩
      rcases h with h | ⟨_, h | ⟨h, _⟩⟩
      · exact absurd h (lt_irrefl _)
      · linarith
      · linarith
    · refine ⟨1, one_pos, fun ε hε _ => ?_⟩
      have e : ((0 : ℤ) : ℝ) + ε * 0 + ε ^ 2 * (c : ℝ) = ε ^ 2 * c := by push_cast; ring
      rw [e]
      have hε2 : 0 < ε ^ 2 := by positivity
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun hne => ?_⟩
      · rcases h with h | ⟨_, h | ⟨_, h⟩⟩
        · exact absurd h (lt_irrefl _)
        · exact absurd h (lt_irrefl _)
        · have : (0 : ℝ) ≤ c := by exact_mod_cast h
          positivity
      · have : (0 : ℝ) ≤ c := by
          by_contra hc; push Not at hc; nlinarith
        exact Or.inr ⟨rfl, Or.inr ⟨rfl, by exact_mod_cast this⟩⟩
      · have hc : c ≠ 0 := by intro hc; exact hne (by subst hc; rfl)
        have : (c : ℝ) ≠ 0 := by exact_mod_cast hc
        exact mul_ne_zero hε2.ne' this
    · refine ⟨|b| / (1 + |(c:ℝ)|), div_pos (abs_pos.mpr hb.ne') (by positivity), fun ε hε hle => ?_⟩
      have hpos : (0:ℝ) < 1 + |(c:ℝ)| := by positivity
      have h1 : ε * (1 + |(c:ℝ)|) ≤ |b| := by rwa [le_div_iff₀ hpos] at hle
      have hab : |b| = b := abs_of_pos hb
      have hc1 : -(ε * |(c:ℝ)|) ≤ ε * c := by
        have := neg_abs_le (c:ℝ); nlinarith
      have hin : 0 < b + ε * c := by nlinarith
      have hposr : 0 < ((0 : ℤ) : ℝ) + ε * b + ε ^ 2 * c := by
        have : ((0 : ℤ) : ℝ) + ε * b + ε ^ 2 * c = ε * (b + ε * c) := by push_cast; ring
        rw [this]; exact mul_pos hε hin
      exact ⟨⟨fun _ => hposr.le, fun _ => Or.inr ⟨rfl, Or.inl hb⟩⟩, fun _ => hposr.ne'⟩
  · refine ⟨1 / (1 + |b| + |(c:ℝ)|), by positivity, fun ε hε hle => ?_⟩
    have hs := small_pert b c ε hε hle
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have hposr : 0 < (a : ℝ) + ε * b + ε ^ 2 * c := by
      have := (abs_lt.mp hs).1; linarith
    exact ⟨⟨fun _ => hposr.le, fun _ => Or.inl ha⟩, fun _ => hposr.ne'⟩
theorem finite_eps {α : Type} (S : Finset α) (P : α → ℝ → Prop)
    (h : ∀ x ∈ S, ∃ e > 0, ∀ ε, 0 < ε → ε ≤ e → P x ε) :
    ∃ e > 0, ∀ x ∈ S, ∀ ε, 0 < ε → ε ≤ e → P x ε := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S ha ih =>
    obtain ⟨e1, he1, h1⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨e2, he2, h2⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    refine ⟨min e1 e2, lt_min he1 he2, ?_⟩
    intro x hx ε hε hle
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h1 ε hε (hle.trans (min_le_left _ _))
    · exact h2 x hx ε hε (hle.trans (min_le_right _ _))
def altSym {m k : ℕ} (sw : Sym2 (Vertex m k) → SymbolicCost) (t : ℕ)
    (ls : Fin t → Fin m) (rs : Fin t → Fin k) : SymbolicCost :=
  ∑ i : Fin t, (cross sw (ls i) (rs i) - cross sw (ls (finRotate t i)) (rs i))
theorem finRotate_ne (t : ℕ) (ht : 2 ≤ t) (i : Fin t) : finRotate t i ≠ i := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
  rw [finRotate_succ_apply]
  intro h
  have h' := congrArg Fin.val h
  rw [Fin.val_add] at h'
  have h1 : ((1 : Fin (n + 2)) : ℕ) = 1 := by simp
  rw [h1] at h'
  by_cases hi : (i : ℕ) + 1 < n + 2
  · rw [Nat.mod_eq_of_lt hi] at h'; omega
  · have : (i : ℕ) + 1 = n + 2 := by omega
    rw [this, Nat.mod_self] at h'; omega
theorem altSym_ne_zero {m k : ℕ} (G : SimpleGraph (Vertex m k)) (w : Sym2 (Vertex m k) → ℝ)
    (t : ℕ) (ht : 2 ≤ t) (ls : Fin t → Fin m) (rs : Fin t → Fin k)
    (hls : Function.Injective ls) (hrs : Function.Injective rs) :
    altSym (symbolicCosts G w) t ls rs ≠ 0 := by
  intro h0
  have h3 := congrArg (fun x => x.2.2) h0
  simp only [altSym, Prod.snd_sum, Prod.snd_sub, Prod.snd_zero] at h3
  rw [Finset.sum_sub_distrib] at h3
  simp only [cross, third_sym, edgeId_cross] at h3
  have hP : ∑ i : Fin t, (2 : ℤ) ^ (g m k (ls i) (rs i)) =
      ∑ e ∈ Finset.univ.image (fun i => g m k (ls i) (rs i)), (2 : ℤ) ^ e := by
    rw [Finset.sum_image]; intro i _ j _ h; exact hrs (g_inj h).2
  have hN : ∑ i : Fin t, (2 : ℤ) ^ (g m k (ls (finRotate t i)) (rs i)) =
      ∑ e ∈ Finset.univ.image (fun i => g m k (ls (finRotate t i)) (rs i)), (2 : ℤ) ^ e := by
    rw [Finset.sum_image]; intro i _ j _ h; exact hrs (g_inj h).2
  have hs := sum_two_pow_inj (Finset.univ.image fun i => g m k (ls i) (rs i))
    (Finset.univ.image fun i => g m k (ls (finRotate t i)) (rs i)) (by rw [← hP, ← hN]; linarith)
  have i0 : Fin t := ⟨0, by omega⟩
  have hm : g m k (ls i0) (rs i0) ∈ Finset.univ.image
      (fun i => g m k (ls (finRotate t i)) (rs i)) := by
    rw [← hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
  obtain ⟨h1, h2⟩ := g_inj hj
  have hji : j = i0 := hrs h2
  subst hji
  exact finRotate_ne t ht j (hls h1)
end
end PTSP.C
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
theorem C.core {m k : ℕ} (G : SimpleGraph (Vertex m k)) (w : Sym2 (Vertex m k) → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      Generic (cross (fun e => realize ε (symbolicCosts G w e))) ∧
      (∀ A B : Assignment m k,
        assignmentCost (cross (fun e => realize ε (symbolicCosts G w e))) A ≤
          assignmentCost (cross (fun e => realize ε (symbolicCosts G w e))) B ↔
        lexLE (assignmentCost (cross (symbolicCosts G w)) A)
          (assignmentCost (cross (symbolicCosts G w)) B)) ∧
      (∀ H : Finset (Sym2 (Vertex m k)),
        OptimalTour (completedGraph G) (fun e => realize ε (symbolicCosts G w e)) H ↔
          SymbolicOptimal (completedGraph G) (symbolicCosts G w) H) := by
  classical
  set sw := symbolicCosts G w with hsw
  let S1 : Finset SymbolicCost :=
    (Finset.univ : Finset (Assignment m k × Assignment m k)).image
      (fun p => assignmentCost (cross sw) p.2 - assignmentCost (cross sw) p.1)
  let S2 : Finset SymbolicCost :=
    (Finset.univ : Finset (Finset (Sym2 (Vertex m k)) × Finset (Sym2 (Vertex m k)))).image
      (fun p => tourCost sw p.2 - tourCost sw p.1)
  let S3 : Finset SymbolicCost := (Finset.range (k + 1)).biUnion (fun t =>
    (Finset.univ : Finset ((Fin t → Fin m) × (Fin t → Fin k))).image
      (fun p => C.altSym sw t p.1 p.2))
  obtain ⟨ε, hε, hP⟩ := C.finite_eps (S1 ∪ S2 ∪ S3)
    (fun x ε => (lexLE 0 x ↔ 0 ≤ realize ε x) ∧ (x ≠ 0 → realize ε x ≠ 0))
    (fun x _ => C.sign_eps x)
  have hP' := fun x hx => hP x hx ε hε le_rfl
  have hac : ∀ A : Assignment m k, assignmentCost (cross (fun e => realize ε (sw e))) A =
      realize ε (assignmentCost (cross sw) A) := by
    intro A; rw [← C.rh_apply]; unfold assignmentCost; rw [map_sum]; rfl
  have htc : ∀ H : Finset (Sym2 (Vertex m k)), tourCost (fun e => realize ε (sw e)) H =
      realize ε (tourCost sw H) := by
    intro H; rw [← C.rh_apply]; unfold tourCost; rw [map_sum]; rfl
  have hle : ∀ x y : SymbolicCost, x - y ∈ S1 ∪ S2 ∪ S3 →
      (realize ε y ≤ realize ε x ↔ lexLE y x) := by
    intro x y hxy
    rw [C.lexLE_iff_sub, (hP' _ hxy).1,
      show realize ε (x - y) = realize ε x - realize ε y from map_sub (C.rh ε) x y, sub_nonneg]
  refine ⟨ε, hε, ?_, ?_, ?_⟩
  · intro t ht ls rs hls hrs
    have hmem : C.altSym sw t ls rs ∈ S1 ∪ S2 ∪ S3 := by
      apply Finset.mem_union_right; rw [Finset.mem_biUnion]
      refine ⟨t, ?_, Finset.mem_image.mpr ⟨(ls, rs), Finset.mem_univ _, rfl⟩⟩
      have := Fintype.card_le_of_injective rs hrs
      simp only [Fintype.card_fin] at this
      exact Finset.mem_range.mpr (by omega)
    have hne := (hP' _ hmem).2 (C.altSym_ne_zero G w t ht ls rs hls hrs)
    convert hne using 1
    rw [← C.rh_apply, C.altSym, map_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [map_sub]; rfl
  · intro a b
    rw [hac, hac]
    apply hle
    apply Finset.mem_union_left; apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
  · intro H
    unfold OptimalTour SymbolicOptimal
    apply and_congr_right; intro _
    apply forall_congr'; intro H'
    apply imp_congr_right; intro _
    rw [htc, htc]
    apply hle
    apply Finset.mem_union_left; apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(H, H'), Finset.mem_univ _, rfl⟩
theorem realization_pf {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (hkm : k ≤ m)
    (G : SimpleGraph (Vertex m k)) (hR : ∀ r s, ¬ G.Adj (.inr r) (.inr s))
    (w : Sym2 (Vertex m k) → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      Generic (cross (fun e => realize ε (symbolicCosts G w e))) ∧
      (∀ d : Load m, ∑ l, d l = k →
        canonical (cross (fun e => realize ε (symbolicCosts G w e))) d =
          canonicalBy lexLE (cross (symbolicCosts G w)) d) ∧
      (∀ H : Finset (Sym2 (Vertex m k)),
        OptimalTour (completedGraph G) (fun e => realize ε (symbolicCosts G w e)) H ↔
          SymbolicOptimal (completedGraph G) (symbolicCosts G w) H) := by
  obtain ⟨ε, hε, hg, ha, ht⟩ := C.core G w
  refine ⟨ε, hε, hg, fun d _ => ?_, ht⟩
  unfold canonical canonicalBy
  rw [C.argminList_congr _ _ _ _ (fun a b => ha a b)]
end PTSP

end
section
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
theorem lemma_5_1_pf {m k : ℕ} (hkm : k ≤ m)
    (G : SimpleGraph (Vertex m k)) (hR : ∀ r s, ¬ G.Adj (.inr r) (.inr s))
    (w : Sym2 (Vertex m k) → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      let sw := symbolicCosts G w
      let rw := fun e => realize ε (sw e)
      Generic (cross rw) ∧
      (∀ (d : Load m) (A : Assignment m k),
        MinimumAssignment (cross rw) d A ↔
          (load A = d ∧ ∀ B : Assignment m k, load B = d →
            lexLE (assignmentCost (cross sw) A) (assignmentCost (cross sw) B))) ∧
      (∀ [NeZero m] [NeZero k], ∀ d : Load m, feasible k d → balanced d →
        coloringForest (cross rw) d = coloringForestBy (canonicalBy lexLE (cross sw)) d) ∧
      (∀ H : Finset (Sym2 (Vertex m k)),
        OptimalTour (completedGraph G) rw H ↔ SymbolicOptimal (completedGraph G) sw H) := by
  obtain ⟨ε, hε, hg, ha, ht⟩ := C.core G w
  refine ⟨ε, hε, ?_⟩
  intro sw rw
  refine ⟨hg, ?_, ?_, ht⟩
  · intro d A
    unfold MinimumAssignment
    apply and_congr_right; intro _
    apply forall_congr'; intro B
    apply imp_congr_right; intro _
    exact ha A B
  · intro _ _ d _ _
    unfold coloringForest
    have : canonical (cross rw) = canonicalBy lexLE (cross sw) := by
      funext d'
      unfold canonical canonicalBy
      rw [C.argminList_congr _ _ _ _ (fun a b => ha a b)]
    rw [this]
end PTSP

end
open ProportionalTSP.Exact
open scoped Classical
theorem solution {m k : ℕ} (hkm : k ≤ m)
    (G : SimpleGraph (Vertex m k)) (hR : ∀ r s, ¬ G.Adj (.inr r) (.inr s))
    (w : Sym2 (Vertex m k) → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      let sw := symbolicCosts G w
      let rw := fun e => realize ε (sw e)
      Generic (cross rw) ∧
      (∀ (d : Load m) (A : Assignment m k),
        MinimumAssignment (cross rw) d A ↔
          (load A = d ∧ ∀ B : Assignment m k, load B = d →
            lexLE (assignmentCost (cross sw) A) (assignmentCost (cross sw) B))) ∧
      (∀ [NeZero m] [NeZero k], ∀ d : Load m, feasible k d → balanced d →
        coloringForest (cross rw) d = coloringForestBy (canonicalBy lexLE (cross sw)) d) ∧
      (∀ H : Finset (Sym2 (Vertex m k)),
        OptimalTour (completedGraph G) rw H ↔ SymbolicOptimal (completedGraph G) sw H) :=
  PTSP.lemma_5_1_pf hkm G hR w

