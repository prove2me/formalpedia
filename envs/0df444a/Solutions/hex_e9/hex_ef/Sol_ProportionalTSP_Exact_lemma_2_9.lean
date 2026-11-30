-- Prove2me | solution 1 for ProportionalTSP.Exact.lemma_2_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:13:29.125059+00:00
-- url     : https://prove2.me/submissions/3f6d4abd-a3a5-4af1-9bd4-23ea2a0584f8

import Definitions.hex_fd.hex_a9.Def_ProportionalTSP_Exact_RAM
import Definitions.hex_50.hex_63.Def_ProportionalTSP_Exact_Symbolic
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
namespace PTSP.B
open ProportionalTSP.Exact
open scoped Classical
section argmin
variable {X K : Type} (le : K → K → Prop) [DecidableRel le]
  (htot : ∀ a b, le a b ∨ le b a) (htrans : ∀ a b c, le a b → le b c → le a c) (cost : X → K)
def stepF : Option X → X → Option X := fun best x => match best with
  | none => some x
  | some y => if le (cost y) (cost x) then some y else some x
include htot htrans in
theorem foldl_aux (xs : List X) : ∀ o : Option X, (o.isSome ∨ xs ≠ []) →
    ∃ y, xs.foldl (stepF le cost) o = some y ∧
      (y ∈ xs ∨ o = some y) ∧ (∀ x ∈ xs, le (cost y) (cost x)) ∧
      (∀ z, o = some z → le (cost y) (cost z)) := by
  have hrefl : ∀ a, le a a := fun a => (htot a a).elim id id
  induction xs with
  | nil =>
    intro o ho
    simp only [ne_eq, not_true_eq_false, or_false] at ho
    obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.mp ho
    exact ⟨y, rfl, Or.inr rfl, by simp, fun z hz => by cases hz; exact hrefl _⟩
  | cons x xs ih =>
    intro o _
    simp only [List.foldl_cons]
    set o' : Option X := stepF le cost o x with ho'
    have hval : ∃ v, o' = some v ∧ (v = x ∨ o = some v) ∧ le (cost v) (cost x) ∧
        (∀ z, o = some z → le (cost v) (cost z)) := by
      cases o with
      | none => exact ⟨x, by simp [ho', stepF], Or.inl rfl, hrefl _, fun z hz => by cases hz⟩
      | some y =>
        by_cases hyx : le (cost y) (cost x)
        · refine ⟨y, by simp [ho', stepF, hyx], Or.inr rfl, hyx, fun z hz => ?_⟩
          cases hz; exact hrefl _
        · refine ⟨x, by simp [ho', stepF, hyx], Or.inl rfl, hrefl _, fun z hz => ?_⟩
          cases hz
          exact (htot (cost x) (cost y)).resolve_right hyx
    obtain ⟨v, hv, hvx, hvle, hvz⟩ := hval
    obtain ⟨y, hy, hymem, hyall, hyo⟩ := ih o' (Or.inl (by simp [hv]))
    have hyv : le (cost y) (cost v) := hyo v hv
    refine ⟨y, hy, ?_, ?_, ?_⟩
    · rcases hymem with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rw [hv] at h; cases h
        rcases hvx with h | h
        · exact Or.inl (h ▸ List.mem_cons_self)
        · exact Or.inr h
    · intro x' hx'
      rcases List.mem_cons.mp hx' with h | h
      · subst h; exact htrans _ _ _ hyv hvle
      · exact hyall x' h
    · intro z hz
      exact htrans _ _ _ hyv (hvz z hz)
include htot htrans in
theorem argminList_spec (xs : List X) (hne : xs ≠ []) :
    ∃ y, argminList le cost xs = some y ∧ y ∈ xs ∧ ∀ x ∈ xs, le (cost y) (cost x) := by
  obtain ⟨y, hy, hmem, hall, -⟩ := foldl_aux le htot htrans cost xs none (Or.inr hne)
  refine ⟨y, (by rw [← hy]; rfl), ?_, hall⟩
  rcases hmem with h | h
  · exact h
  · cases h
end argmin
variable {m k : ℕ}
theorem load_eq_sum (A : Assignment m k) (l : Fin m) :
    load A l = ∑ r, if A r = l then 1 else 0 := by
  unfold load; rw [Finset.card_filter]
theorem sum_load (A : Assignment m k) : ∑ l, load A l = k := by
  simp only [load]
  rw [← Finset.card_eq_sum_card_fiberwise (f := A) (fun _ _ => Finset.mem_univ _)]
  simp
theorem load_update (A : Assignment m k) (r : Fin k) (j l : Fin m) :
    load (Function.update A r j) l + (if A r = l then 1 else 0) =
      load A l + (if j = l then 1 else 0) := by
  rw [load_eq_sum, load_eq_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have : ∑ x ∈ Finset.univ.erase r, (if Function.update A r j x = l then 1 else 0) =
      ∑ x ∈ Finset.univ.erase r, (if A x = l then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]; simp only [Function.update_self]; omega
theorem cost_update (w : Fin m → Fin k → ℝ) (A : Assignment m k) (r : Fin k) (j : Fin m) :
    assignmentCost w (Function.update A r j) + w (A r) r = assignmentCost w A + w j r := by
  unfold assignmentCost
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have : ∑ x ∈ Finset.univ.erase r, w (Function.update A r j x) x =
      ∑ x ∈ Finset.univ.erase r, w (A x) x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]; simp only [Function.update_self]; ring
theorem exists_assignment (d : Load m) (hd : ∑ l, d l = k) : ∃ A : Assignment m k, load A = d := by
  have hc : Fintype.card (Fin k) = Fintype.card (Σ l : Fin m, Fin (d l)) := by simp [hd]
  let e : Fin k ≃ Σ l : Fin m, Fin (d l) := Fintype.equivOfCardEq hc
  refine ⟨fun r => (e r).1, ?_⟩
  funext l
  simp only [load]
  have h1 : (Finset.univ.filter (fun r => (e r).1 = l)).card =
      (Finset.univ.filter (fun x : (Σ l : Fin m, Fin (d l)) => x.1 = l)).card := by
    apply Finset.card_bij (fun r _ => e r)
    · intro r hr; simpa using hr
    · intro a _ b _ h; exact e.injective h
    · intro x hx
      exact ⟨e.symm x, by simpa using hx, by simp⟩
  rw [h1]
  have h2 : (Finset.univ.filter (fun x : (Σ l : Fin m, Fin (d l)) => x.1 = l)) =
      (Finset.univ : Finset (Fin (d l))).map ⟨Sigma.mk l, sigma_mk_injective⟩ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; exact ⟨b, rfl⟩
    · rintro ⟨b', h⟩; cases h; rfl
  rw [h2]; simp
theorem mem_assignmentList (A : Assignment m k) : A ∈ assignmentList m k := by
  simp [assignmentList, List.mem_mergeSort]
theorem canonical_min [NeZero m] (w : Fin m → Fin k → ℝ) (d : Load m) (hd : ∑ l, d l = k) :
    MinimumAssignment w d (canonical w d) := by
  obtain ⟨A0, hA0⟩ := exists_assignment d hd
  set xs := (assignmentList m k).filter (fun A => decide (load A = d)) with hxs
  have hne : xs ≠ [] := by
    intro h
    have : A0 ∈ xs := by simp [hxs, mem_assignmentList, hA0]
    rw [h] at this; simp at this
  obtain ⟨y, hy, hmem, hall⟩ := argminList_spec (· ≤ ·) (fun a b => le_total a b)
    (fun a b c => le_trans) (assignmentCost w) xs hne
  have hcan : canonical w d = y := by
    simp only [canonical, canonicalBy]
    rw [← hxs, hy]; rfl
  rw [hcan]
  have hyd : load y = d := by have := (List.mem_filter.mp hmem).2; simpa using this
  refine ⟨hyd, fun B hB => hall B ?_⟩
  simp [hxs, mem_assignmentList, hB]
theorem load_canonical [NeZero m] (w : Fin m → Fin k → ℝ) (d : Load m) (hd : ∑ l, d l = k) :
    load (canonical w d) = d := (canonical_min w d hd).1
theorem sum_price_eq (a : Fin m → ℝ) (A : Assignment m k) :
    ∑ r, a (A r) = ∑ l, (load A l : ℝ) * a l := by
  rw [← Finset.sum_fiberwise Finset.univ A (fun r => a (A r))]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_congr rfl (g := fun _ => a l)]
  · simp [load]
  · intro r hr; simp at hr; rw [hr]
theorem tight_adj_le (w : Fin m → Fin k → ℝ) (a : Fin m → ℝ) (A : Assignment m k)
    (hA : TightAssignment w a A) (B : Assignment m k) :
    assignmentCost w A + ∑ l, (load A l : ℝ) * a l ≤
      assignmentCost w B + ∑ l, (load B l : ℝ) * a l := by
  rw [← sum_price_eq, ← sum_price_eq]
  unfold assignmentCost
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun r _ => (hA r).2 (B r) (Finset.mem_univ _))
theorem tight_min (w : Fin m → Fin k → ℝ) (a : Fin m → ℝ) (A : Assignment m k)
    (hA : TightAssignment w a A) : MinimumAssignment w (load A) A := by
  refine ⟨rfl, fun B hB => ?_⟩
  have := tight_adj_le w a A hA B
  rw [hB] at this; linarith
theorem tight_shift (w : Fin m → Fin k → ℝ) (a : Fin m → ℝ) (c : ℝ) (A : Assignment m k) :
    TightAssignment w (fun l => c + a l) A ↔ TightAssignment w a A := by
  unfold TightAssignment TightEdge
  constructor
  · intro h r; refine ⟨Finset.mem_univ _, fun j hj => ?_⟩; have := (h r).2 j hj; linarith
  · intro h r; refine ⟨Finset.mem_univ _, fun j hj => ?_⟩; have := (h r).2 j hj; linarith
theorem fp_spec [NeZero m] (d : Load m) (h : ∃ l, 0 < d l) :
    0 < d (firstPositive d) ∧ ∀ l, l < firstPositive d → d l = 0 := by
  have hs : ((List.finRange m).find? (fun l => decide (0 < d l))).isSome := by
    rw [List.find?_isSome]
    obtain ⟨l, hl⟩ := h
    exact ⟨l, List.mem_finRange l, by simpa using hl⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
  have hfp : firstPositive d = b := by simp [firstPositive, hb]
  rw [hfp]
  rw [List.find?_eq_some_iff_getElem] at hb
  obtain ⟨hpb, i, hi, hib, hbefore⟩ := hb
  refine ⟨by simpa using hpb, fun l hl => ?_⟩
  have hbi : b.val = i := by rw [← hib]; simp
  have hli : l.val < i := by rw [← hbi]; exact hl
  have := hbefore l.val hli
  simp only [List.getElem_finRange, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, not_lt, nonpos_iff_eq_zero] at this
  simpa using this
theorem fp_eq [NeZero m] (d : Load m) (p : Fin m) (hp : 0 < d p) (hlt : ∀ l, l < p → d l = 0) :
    firstPositive d = p := by
  obtain ⟨h1, h2⟩ := fp_spec d ⟨p, hp⟩
  rcases lt_trichotomy (firstPositive d) p with h | h | h
  · have := hlt _ h; omega
  · exact h
  · have := h2 p h; omega
theorem exists_pos_of_sum [NeZero m] (d : Load m) (hk : 1 ≤ k) (hd : ∑ l, d l = k) :
    ∃ l, 0 < d l := by
  by_contra h
  push Not at h
  have : ∑ l, d l = 0 := Finset.sum_eq_zero (fun l _ => by have := h l; omega)
  omega
theorem plusUnit_apply (u : Load m) (j l : Fin m) :
    plusUnit u j l = u l + if l = j then 1 else 0 := by
  simp [plusUnit, unitLoad]
theorem removeFirst_apply [NeZero m] (d : Load m) (l : Fin m) :
    removeFirst d l = d l - if l = firstPositive d then 1 else 0 := by
  simp [removeFirst, unitLoad]
theorem sum_plusUnit (u : Load m) (j : Fin m) : ∑ l, plusUnit u j l = ∑ l, u l + 1 := by
  simp only [plusUnit_apply, Finset.sum_add_distrib]
  simp
theorem sum_removeFirst [NeZero m] (d : Load m) (h : 0 < d (firstPositive d)) :
    ∑ l, removeFirst d l + 1 = ∑ l, d l := by
  have := sum_plusUnit (removeFirst d) (firstPositive d)
  rw [← this]
  apply Finset.sum_congr rfl
  intro l _
  rw [plusUnit_apply, removeFirst_apply]
  split_ifs with hl
  · subst hl; omega
  · omega
theorem plusUnit_removeFirst_fp [NeZero m] (d : Load m) (h : 0 < d (firstPositive d)) :
    plusUnit (removeFirst d) (firstPositive d) = d := by
  funext l
  rw [plusUnit_apply, removeFirst_apply]
  split_ifs with hl
  · subst hl; omega
  · omega
end PTSP.B

end
section
namespace PTSP.B
open ProportionalTSP.Exact
open scoped Classical
variable {m k : ℕ}
theorem finRotate_val (t : ℕ) (i : Fin t) : ((finRotate t) i).val = (i.val + 1) % t := by
  rw [finRotate_apply]; simp [Fin.val_add]
theorem min_window {α : Type} [Fintype α] (l : ℕ → α) :
    ∃ t a, 0 < t ∧ l (a + t) = l a ∧ ∀ i j, i < t → j < t → l (a + i) = l (a + j) → i = j := by
  have hex : ∃ t, 0 < t ∧ ∃ a, l (a + t) = l a := by
    obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card α + 1) => l i) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
    · exact ⟨y - x, by omega, x, by rw [Nat.add_sub_cancel' h.le]; exact he.symm⟩
    · exact ⟨x - y, by omega, y, by rw [Nat.add_sub_cancel' h.le]; exact he⟩
  classical
  let t := Nat.find hex
  obtain ⟨htpos, a, ha⟩ := Nat.find_spec hex
  refine ⟨t, a, htpos, ha, ?_⟩
  intro i j hi hj hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.find_min hex (show j - i < t by omega)
    apply this
    exact ⟨by omega, a + i, by rw [show a + i + (j - i) = a + j by omega]; exact hij.symm⟩
  · have := Nat.find_min hex (show i - j < t by omega)
    apply this
    exact ⟨by omega, a + j, by rw [show a + j + (i - j) = a + i by omega]; exact hij⟩
theorem dir_window (l : ℕ → Fin m) (r : ℕ → Fin k) (hstep : ∀ i, l (i + 1) ≠ l i)
    (hdet : ∀ i j, r i = r j → l (i + 1) = l (j + 1)) :
    ∃ t a, 2 ≤ t ∧ l (a + t) = l a ∧
      (∀ i j, i < t → j < t → l (a + i) = l (a + j) → i = j) ∧
      (∀ i j, i < t → j < t → r (a + i) = r (a + j) → i = j) := by
  obtain ⟨t, a, ht, hla, hinj⟩ := min_window l
  refine ⟨t, a, ?_, hla, hinj, ?_⟩
  · by_contra h
    have : t = 1 := by omega
    subst this
    exact hstep a hla
  · intro i j hi hj hr
    have h1 := hdet _ _ hr
    rw [show a + i + 1 = a + (i + 1) by omega, show a + j + 1 = a + (j + 1) by omega] at h1
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · by_cases hj1 : j + 1 < t
      · have := hinj _ _ (by omega) hj1 h1; omega
      · have hj1' : j + 1 = t := by omega
        rw [hj1', hla, show a = a + 0 by rfl] at h1
        have := hinj _ _ (by omega) (by omega) h1; omega
    · by_cases hi1 : i + 1 < t
      · have := hinj _ _ hi1 (by omega) h1; omega
      · have hi1' : i + 1 = t := by omega
        rw [hi1', hla, show a = a + 0 by rfl] at h1
        have := hinj _ _ (by omega) (by omega) h1.symm; omega
theorem window_cycle (l : ℕ → Fin m) (r : ℕ → Fin k) (t a : ℕ) (hla : l (a + t) = l a)
    (hl : ∀ i j, i < t → j < t → l (a + i) = l (a + j) → i = j)
    (hr : ∀ i j, i < t → j < t → r (a + i) = r (a + j) → i = j) :
    ∃ ls : Fin t → Fin m, ∃ rs : Fin t → Fin k, Function.Injective ls ∧ Function.Injective rs ∧
      (∀ i, ls i = l (a + i) ∧ rs i = r (a + i)) ∧ ∀ i, ls (finRotate t i) = l (a + i + 1) := by
  refine ⟨fun i => l (a + i), fun i => r (a + i), ?_, ?_, fun i => ⟨rfl, rfl⟩, ?_⟩
  · intro i j h; exact Fin.ext (hl _ _ i.2 j.2 h)
  · intro i j h; exact Fin.ext (hr _ _ i.2 j.2 h)
  · intro i
    simp only [finRotate_val]
    by_cases h : i.val + 1 < t
    · rw [Nat.mod_eq_of_lt h]; rfl
    · have : i.val + 1 = t := by have := i.2; omega
      rw [this, Nat.mod_self, show a + i.val + 1 = a + t by omega, hla]; simp
theorem sum_swap {M : Type} [AddCommGroup M] (g : Fin m → Fin k → M) (B C : Assignment m k)
    (X : Finset (Fin k)) :
    ∑ r, g (if r ∈ X then C r else B r) r =
      ∑ r, g (B r) r + ∑ r ∈ X, (g (C r) r - g (B r) r) := by
  have h1 : ∑ r, g (if r ∈ X then C r else B r) r =
      ∑ r ∈ X, g (C r) r + ∑ r ∈ Finset.univ \ X, g (B r) r := by
    rw [← Finset.sum_add_sum_compl X]
    congr 1
    · apply Finset.sum_congr rfl; intro r hr; simp [hr]
    · rw [Finset.compl_eq_univ_sdiff]
      apply Finset.sum_congr rfl; intro r hr
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hr; simp [hr]
  have h2 : ∑ r, g (B r) r = ∑ r ∈ X, g (B r) r + ∑ r ∈ Finset.univ \ X, g (B r) r := by
    rw [← Finset.sum_add_sum_compl X, Finset.compl_eq_univ_sdiff]
  rw [h1, h2, Finset.sum_sub_distrib]; abel
theorem swap_false (w : Fin m → Fin k → ℝ) (hw : Generic w) (B C : Assignment m k)
    (hB : ∀ B2 : Assignment m k, load B2 = load B → assignmentCost w B ≤ assignmentCost w B2)
    (hC : ∀ C2 : Assignment m k, load C2 = load C → assignmentCost w C ≤ assignmentCost w C2)
    (t : ℕ) (ht : 2 ≤ t) (ls : Fin t → Fin m) (rs : Fin t → Fin k)
    (hls : Function.Injective ls) (hrs : Function.Injective rs)
    (hBr : ∀ i, B (rs i) = ls i) (hCr : ∀ i, C (rs i) = ls (finRotate t i)) : False := by
  set X := Finset.univ.image rs with hX
  have hsumX : ∀ f : Fin k → ℝ, ∑ r ∈ X, f r = ∑ i, f (rs i) := by
    intro f; rw [hX, Finset.sum_image (fun a _ b _ h => hrs h)]
  set S := ∑ i, (w (ls i) (rs i) - w (ls (finRotate t i)) (rs i)) with hS
  have hS0 : S ≠ 0 := hw t ht ls rs hls hrs
  have hrot : ∀ f : Fin m → ℝ, ∑ i, f (ls (finRotate t i)) = ∑ i, f (ls i) :=
    fun f => Equiv.sum_comp (finRotate t) (fun i => f (ls i))
  have hloadB : ∀ l, (load (fun r => if r ∈ X then C r else B r) l : ℝ) = load B l := by
    intro l
    have := sum_swap (fun l' (_ : Fin k) => (if l' = l then (1 : ℝ) else 0)) B C X
    rw [load_eq_sum, load_eq_sum]; push_cast
    rw [this, hsumX, Finset.sum_sub_distrib]
    simp only [hBr, hCr]
    rw [hrot (fun l' => if l' = l then (1 : ℝ) else 0)]; ring
  have hloadC : ∀ l, (load (fun r => if r ∈ X then B r else C r) l : ℝ) = load C l := by
    intro l
    have := sum_swap (fun l' (_ : Fin k) => (if l' = l then (1 : ℝ) else 0)) C B X
    rw [load_eq_sum, load_eq_sum]; push_cast
    rw [this, hsumX, Finset.sum_sub_distrib]
    simp only [hBr, hCr]
    rw [hrot (fun l' => if l' = l then (1 : ℝ) else 0)]; ring
  have hcB : assignmentCost w (fun r => if r ∈ X then C r else B r) = assignmentCost w B - S := by
    unfold assignmentCost
    rw [sum_swap w B C X, hsumX, hS]; simp only [hBr, hCr]
    try (rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring)
  have hcC : assignmentCost w (fun r => if r ∈ X then B r else C r) = assignmentCost w C + S := by
    unfold assignmentCost
    rw [sum_swap w C B X, hsumX, hS]; simp only [hBr, hCr]
    try (rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring)
  have h1 := hB _ (funext fun l => by exact_mod_cast hloadB l)
  have h2 := hC _ (funext fun l => by exact_mod_cast hloadC l)
  rw [hcB] at h1; rw [hcC] at h2
  exact hS0 (by linarith)
theorem cycle_of_flow (B C : Assignment m k) (r0 : Fin k) (h0 : B r0 ≠ C r0)
    (hflow : ∀ r, B r ≠ C r → ∃ r', B r' ≠ C r' ∧ B r' = C r) :
    ∃ t, 2 ≤ t ∧ ∃ ls : Fin t → Fin m, ∃ rs : Fin t → Fin k,
      Function.Injective ls ∧ Function.Injective rs ∧
      (∀ i, B (rs i) = ls i) ∧ (∀ i, C (rs i) = ls (finRotate t i)) := by
  let nxt : Fin k → Fin k := fun r =>
    if h : ∃ r', B r' ≠ C r' ∧ B r' = C r then Classical.choose h else r
  let rr : ℕ → Fin k := fun n => nxt^[n] r0
  have hrr : ∀ n, rr (n + 1) = nxt (rr n) := fun n => Function.iterate_succ_apply' nxt n r0
  have hD : ∀ n, B (rr n) ≠ C (rr n) ∧ B (rr (n + 1)) = C (rr n) := by
    intro n
    induction n with
    | zero =>
      have hex := hflow r0 h0
      have : rr 1 = Classical.choose hex := by rw [hrr]; simp [rr, nxt, hex]
      exact ⟨h0, by rw [this]; exact (Classical.choose_spec hex).2⟩
    | succ n ih =>
      have hD1 : B (rr (n + 1)) ≠ C (rr (n + 1)) := by
        rw [hrr]
        have hex := hflow _ ih.1
        simp only [nxt, hex, dite_true]
        exact (Classical.choose_spec hex).1
      have hex := hflow _ hD1
      have : rr (n + 2) = Classical.choose hex := by rw [hrr]; simp [nxt, hex]
      exact ⟨hD1, by rw [this]; exact (Classical.choose_spec hex).2⟩
  let l : ℕ → Fin m := fun n => B (rr n)
  have hstep : ∀ i, l (i + 1) ≠ l i := by
    intro i; simp only [l]; rw [(hD i).2]; exact (hD i).1.symm
  have hdet : ∀ i j, rr i = rr j → l (i + 1) = l (j + 1) := by
    intro i j h; simp only [l]; rw [(hD i).2, (hD j).2, h]
  obtain ⟨t, a, ht, hla, hl, hr⟩ := dir_window l rr hstep hdet
  obtain ⟨ls, rs, hls, hrs, hdef, hrot⟩ := window_cycle l rr t a hla hl hr
  refine ⟨t, ht, ls, rs, hls, hrs, fun i => ?_, fun i => ?_⟩
  · rw [(hdef i).1, (hdef i).2]
  · rw [hrot i, (hdef i).2]; simp only [l]; rw [(hD _).2]
theorem flow_of_load (B C : Assignment m k) (v : Fin m) (hle : load C v ≤ load B v)
    (r : Fin k) (hr : B r ≠ C r) (hv : C r = v) : ∃ r', B r' ≠ C r' ∧ B r' = v := by
  by_contra hno
  push Not at hno
  have hsub : Finset.univ.filter (fun r' => B r' = v) ⊂ Finset.univ.filter (fun r' => C r' = v) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨r, by simp [hv], by simp; intro h; exact hr (h.trans hv.symm)⟩
    · intro r' hr'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
      by_cases h : B r' = C r'
      · rw [← h]; exact hr'
      · exact absurd hr' (hno r' h)
  have := Finset.card_lt_card hsub
  simp only [load] at hle; omega
theorem min_unique (w : Fin m → Fin k → ℝ) (hw : Generic w) (d : Load m) (B C : Assignment m k)
    (hB : MinimumAssignment w d B) (hC : MinimumAssignment w d C) : B = C := by
  by_contra hne
  obtain ⟨r0, h0⟩ : ∃ r, B r ≠ C r := by
    by_contra h; push Not at h; exact hne (funext h)
  have hflow : ∀ r, B r ≠ C r → ∃ r', B r' ≠ C r' ∧ B r' = C r := by
    intro r hr
    exact flow_of_load B C (C r) (by rw [hB.1, hC.1]) r hr rfl
  obtain ⟨t, ht, ls, rs, hls, hrs, hBr, hCr⟩ := cycle_of_flow B C r0 h0 hflow
  exact swap_false w hw B C (fun B2 h => hB.2 B2 (h.trans hB.1))
    (fun C2 h => hC.2 C2 (h.trans hC.1)) t ht ls rs hls hrs hBr hCr
theorem eq_canonical [NeZero m] (w : Fin m → Fin k → ℝ) (hw : Generic w) (A : Assignment m k)
    (hA : MinimumAssignment w (load A) A) : A = canonical w (load A) :=
  min_unique w hw _ A _ hA (canonical_min w (load A) (sum_load A))
theorem RP [NeZero m] (w : Fin m → Fin k → ℝ) (hw : Generic w) (u : Load m)
    (hu : ∑ l, u l + 1 = k) (i j : Fin m) (hij : i ≠ j) (r : Fin k)
    (h : canonical w (plusUnit u j) r = i) : canonical w (plusUnit u i) r = i := by
  by_contra hne
  set B := canonical w (plusUnit u j)
  set C := canonical w (plusUnit u i)
  have hsB : ∑ l, plusUnit u j l = k := by rw [sum_plusUnit]; exact hu
  have hsC : ∑ l, plusUnit u i l = k := by rw [sum_plusUnit]; exact hu
  have hBm := canonical_min w _ hsB
  have hCm := canonical_min w _ hsC
  have hr : B r ≠ C r := by rw [h]; exact fun h' => hne h'.symm
  have hflow : ∀ r', B r' ≠ C r' → ∃ r'', B r'' ≠ C r'' ∧ B r'' = C r' := by
    intro r' hr'
    by_cases hv : C r' = i
    · exact ⟨r, hr, h.trans hv.symm⟩
    · apply flow_of_load B C (C r') _ r' hr' rfl
      rw [hBm.1, hCm.1, plusUnit_apply, plusUnit_apply, if_neg hv]; omega
  obtain ⟨t, ht, ls, rs, hls, hrs, hBr, hCr⟩ := cycle_of_flow B C r hr hflow
  exact swap_false w hw B C (fun B2 hh => hBm.2 B2 (hh.trans hBm.1))
    (fun C2 hh => hCm.2 C2 (hh.trans hCm.1)) t ht ls rs hls hrs hBr hCr
noncomputable def au [NeZero m] (w : Fin m → Fin k → ℝ) (u : Load m) : Fin m → ℝ :=
  fun l => - assignmentCost w (canonical w (plusUnit u l))
theorem load_update_plusUnit (A : Assignment m k) (u : Load m) (l j : Fin m) (r : Fin k)
    (hA : load A = plusUnit u l) (hr : A r = l) :
    load (Function.update A r j) = plusUnit u j := by
  funext x
  have := load_update A r j x
  rw [hA, plusUnit_apply, hr] at this
  rw [plusUnit_apply]
  have e1 : (if l = x then 1 else 0) = (if x = l then 1 else 0) := by
    by_cases h : x = l
    · subst h; simp
    · simp [h, Ne.symm h]
  have e2 : (if j = x then 1 else 0) = (if x = j then 1 else 0) := by
    by_cases h : x = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [e1, e2] at this
  split_ifs at this ⊢ <;> omega
theorem tight_au [NeZero m] (w : Fin m → Fin k → ℝ) (hw : Generic w) (u : Load m)
    (hu : ∑ l, u l + 1 = k) (i : Fin m) :
    TightAssignment w (au w u) (canonical w (plusUnit u i)) := by
  intro r
  refine ⟨Finset.mem_univ _, fun j _ => ?_⟩
  set l := canonical w (plusUnit u i) r with hl
  have hs : ∀ x, ∑ y, plusUnit u x y = k := fun x => by rw [sum_plusUnit]; exact hu
  have hAl : canonical w (plusUnit u l) r = l := by
    by_cases hli : l = i
    · rw [hli]; exact hli ▸ hl.symm
    · exact RP w hw u hu l i hli r hl.symm
  by_cases hjl : j = l
  · rw [hjl]
  · set Al := canonical w (plusUnit u l)
    have hload := load_update_plusUnit Al u l j r (load_canonical w _ (hs l)) hAl
    have hmin := (canonical_min w (plusUnit u j) (hs j)).2 _ hload
    have hc := cost_update w Al r j
    rw [hAl] at hc
    simp only [au]
    linarith
theorem np_eq [NeZero m] (w : Fin m → Fin k → ℝ) (d : Load m) :
    normalizedPrices w d = fun j => assignmentCost w (canonical w d) + au w (removeFirst d) j := by
  funext j; simp [normalizedPrices, au]; ring
theorem tight_np [NeZero m] (w : Fin m → Fin k → ℝ) (hw : Generic w) (hk : 1 ≤ k) (d : Load m)
    (hd : ∑ l, d l = k) (j : Fin m) :
    TightAssignment w (normalizedPrices w d) (canonical w (plusUnit (removeFirst d) j)) := by
  have hpos := (fp_spec d (exists_pos_of_sum d hk hd)).1
  rw [np_eq, tight_shift]
  apply tight_au w hw
  rw [sum_removeFirst d hpos, hd]
theorem tight_np_self [NeZero m] (w : Fin m → Fin k → ℝ) (hw : Generic w) (hk : 1 ≤ k) (d : Load m)
    (hd : ∑ l, d l = k) : TightAssignment w (normalizedPrices w d) (canonical w d) := by
  have hpos := (fp_spec d (exists_pos_of_sum d hk hd)).1
  have := tight_np w hw hk d hd (firstPositive d)
  rwa [plusUnit_removeFirst_fp d hpos] at this
theorem np_fp [NeZero m] (w : Fin m → Fin k → ℝ) (hk : 1 ≤ k) (d : Load m) (hd : ∑ l, d l = k) :
    normalizedPrices w d (firstPositive d) = 0 := by
  have hpos := (fp_spec d (exists_pos_of_sum d hk hd)).1
  simp [normalizedPrices, plusUnit_removeFirst_fp d hpos]
theorem np_le [NeZero m] (w : Fin m → Fin k → ℝ) (hk : 1 ≤ k) (d : Load m) (hd : ∑ l, d l = k)
    (a' : Fin m → ℝ) (ha' : TightAssignment w a' (canonical w d)) (hp : a' (firstPositive d) = 0)
    (j : Fin m) : normalizedPrices w d j ≤ a' j := by
  have hpos := (fp_spec d (exists_pos_of_sum d hk hd)).1
  set D := plusUnit (removeFirst d) j
  have hsD : ∑ l, D l = k := by rw [sum_plusUnit, sum_removeFirst d hpos, hd]
  have hadj := tight_adj_le w a' _ ha' (canonical w D)
  rw [load_canonical w d hd, load_canonical w D hsD] at hadj
  have hDl : ∀ l, (D l : ℝ) = d l - (if l = firstPositive d then 1 else 0) +
      (if l = j then 1 else 0) := by
    intro l
    simp only [D, plusUnit_apply, removeFirst_apply]
    by_cases h1 : l = firstPositive d
    · rw [if_pos h1, if_pos h1, h1]; push_cast [Nat.cast_sub hpos]; split_ifs <;> ring
    · rw [if_neg h1, if_neg h1, Nat.sub_zero]; push_cast; split_ifs <;> ring
  have hsum : ∑ l, (D l : ℝ) * a' l = ∑ l, (d l : ℝ) * a' l - a' (firstPositive d) + a' j := by
    simp only [hDl, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp
  rw [hsum, hp] at hadj
  simp only [normalizedPrices]
  linarith
end PTSP.B

end
section
namespace PTSP.B
open ProportionalTSP.Exact
open scoped Classical
variable {m k : ℕ}
theorem tight_cycle_false (w : Fin m → Fin k → ℝ) (hw : Generic w) (a : Fin m → ℝ)
    (t : ℕ) (ht : 2 ≤ t) (ls : Fin t → Fin m) (rs : Fin t → Fin k)
    (hls : Function.Injective ls) (hrs : Function.Injective rs)
    (h1 : ∀ i, TightEdge w a Finset.univ (ls i) (rs i))
    (h2 : ∀ i, TightEdge w a Finset.univ (ls (finRotate t i)) (rs i)) : False := by
  apply hw t ht ls rs hls hrs
  have heq : ∀ i, w (ls i) (rs i) - w (ls (finRotate t i)) (rs i) =
      a (ls (finRotate t i)) - a (ls i) := by
    intro i
    have e1 := (h1 i).2 (ls (finRotate t i)) (Finset.mem_univ _)
    have e2 := (h2 i).2 (ls i) (Finset.mem_univ _)
    linarith
  rw [Finset.sum_congr rfl (fun i _ => heq i), Finset.sum_sub_distrib,
    Equiv.sum_comp (finRotate t) (fun i => a (ls i))]
  ring
def TAdj (T : Fin m → Fin k → Prop) : Vertex m k → Vertex m k → Prop
  | .inl l, .inr r => T l r
  | .inr r, .inl l => T l r
  | _, _ => False
theorem TAdj.symm {T : Fin m → Fin k → Prop} {x y : Vertex m k} (h : TAdj T x y) : TAdj T y x := by
  cases x <;> cases y <;> simp_all [TAdj]
theorem TAdj.side {T : Fin m → Fin k → Prop} {x y : Vertex m k} (h : TAdj T x y) :
    x.isLeft = !y.isLeft := by
  cases x <;> cases y <;> simp_all [TAdj]
structure PCyc (T : Fin m → Fin k → Prop) (c : ℕ → Vertex m k) (P : ℕ) : Prop where
  per : ∀ j, c (j + P) = c j
  inj : ∀ x y, x < P → y < P → c x = c y → x = y
  adj : ∀ j, TAdj T (c j) (c (j + 1))
  three : 3 ≤ P
theorem pcyc_of_walk (T : Fin m → Fin k → Prop) (v : ℕ → Vertex m k)
    (hadj : ∀ n, TAdj T (v n) (v (n + 1))) (hnb : ∀ n, v (n + 2) ≠ v n) :
    ∃ c P, PCyc T c P := by
  obtain ⟨P, a, hP, hva, hinj⟩ := min_window v
  have hP3 : 3 ≤ P := by
    by_contra h
    interval_cases P
    · have := hadj a; rw [hva] at this; cases hx : v a <;> rw [hx] at this <;> simp [TAdj] at this
    · exact hnb a hva
  refine ⟨fun j => v (a + j % P), P, ⟨?_, ?_, ?_, hP3⟩⟩
  · intro j; simp
  · intro x y hx hy h
    simp only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
    exact hinj x y hx hy h
  · intro j
    have hjP : j % P < P := Nat.mod_lt _ (by omega)
    by_cases h : j % P + 1 < P
    · have : (j + 1) % P = j % P + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < P by omega)]
        exact Nat.mod_eq_of_lt h
      simp only [this]
      exact hadj _
    · have h1 : j % P + 1 = P := by omega
      have : (j + 1) % P = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < P by omega), h1, Nat.mod_self]
      simp only [this, Nat.add_zero]
      have := hadj (a + j % P)
      rwa [show a + j % P + 1 = a + P by omega, hva] at this
theorem pcyc_shift {T : Fin m → Fin k → Prop} {c : ℕ → Vertex m k} {P : ℕ} (h : PCyc T c P) :
    PCyc T (fun j => c (j + 1)) P := by
  refine ⟨fun j => by show c (j + P + 1) = c (j + 1); rw [show j + P + 1 = (j + 1) + P by omega, h.per], ?_,
    fun j => h.adj (j + 1), h.three⟩
  intro x y hx hy hxy
  change c (x + 1) = c (y + 1) at hxy
  have h3 := h.three
  by_cases hx1 : x + 1 < P <;> by_cases hy1 : y + 1 < P
  · have := h.inj _ _ hx1 hy1 hxy; omega
  · have : y + 1 = P := by omega
    rw [this, show P = 0 + P by omega, h.per] at hxy
    have := h.inj _ _ hx1 (by omega) hxy; omega
  · have : x + 1 = P := by omega
    rw [this, show P = 0 + P by omega, h.per] at hxy
    have := h.inj _ _ (by omega) hy1 hxy; omega
  · omega
theorem pcyc_left {T : Fin m → Fin k → Prop} {c : ℕ → Vertex m k} {P : ℕ} (h : PCyc T c P) :
    ∃ c', PCyc T c' P ∧ (c' 0).isLeft := by
  by_cases h0 : (c 0).isLeft
  · exact ⟨c, h, h0⟩
  · refine ⟨_, pcyc_shift h, ?_⟩
    have := (h.adj 0).side
    simp only [Nat.zero_add] at this ⊢
    cases hc : (c 1).isLeft <;> simp_all
theorem cycle_of_pcyc [NeZero m] [NeZero k] {T : Fin m → Fin k → Prop} {c : ℕ → Vertex m k}
    {P : ℕ} (h : PCyc T c P) (h0 : (c 0).isLeft) :
    ∃ t, 2 ≤ t ∧ ∃ ls : Fin t → Fin m, ∃ rs : Fin t → Fin k,
      Function.Injective ls ∧ Function.Injective rs ∧
      ∀ i, T (ls i) (rs i) ∧ T (ls (finRotate t i)) (rs i) := by
  have hpar : ∀ j, (c j).isLeft = decide (j % 2 = 0) := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      have := (h.adj j).side
      rw [ih] at this
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj
      · have : (j + 1) % 2 = 1 := by omega
        cases hc : (c (j + 1)).isLeft <;> simp_all
      · have : (j + 1) % 2 = 0 := by omega
        cases hc : (c (j + 1)).isLeft <;> simp_all
  have hPe : P % 2 = 0 := by
    have := hpar P; rw [show P = 0 + P by omega, h.per] at this
    rw [h0] at this; simp at this; omega
  set t := P / 2 with ht
  have hPt : P = 2 * t := by omega
  have h3 := h.three
  have getL : ∀ j, j % 2 = 0 → ∃ l, c j = .inl l := by
    intro j hj
    have := hpar j; rw [hj] at this
    cases hc : c j with
    | inl l => exact ⟨l, rfl⟩
    | inr r => rw [hc] at this; simp at this
  have getR : ∀ j, j % 2 = 1 → ∃ r, c j = .inr r := by
    intro j hj
    have := hpar j; rw [hj] at this
    cases hc : c j with
    | inl l => rw [hc] at this; simp at this
    | inr r => exact ⟨r, rfl⟩
  let ls : Fin t → Fin m := fun i => Classical.choose (getL (2 * i) (by omega))
  let rs : Fin t → Fin k := fun i => Classical.choose (getR (2 * i + 1) (by omega))
  have hls : ∀ i : Fin t, c (2 * i) = .inl (ls i) := fun i => Classical.choose_spec (getL (2 * i) (by omega))
  have hrs : ∀ i : Fin t, c (2 * i + 1) = .inr (rs i) :=
    fun i => Classical.choose_spec (getR (2 * i + 1) (by omega))
  refine ⟨t, by omega, ls, rs, ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · intro i j hij
    have := h.inj (2 * i) (2 * j) (by omega) (by omega) (by rw [hls, hls, hij])
    exact Fin.ext (by omega)
  · intro i j hij
    have := h.inj (2 * i + 1) (2 * j + 1) (by omega) (by omega) (by rw [hrs, hrs, hij])
    exact Fin.ext (by omega)
  · have := h.adj (2 * i); rw [hls, hrs] at this; exact this
  · have := h.adj (2 * i + 1)
    have hrot : c (2 * i + 1 + 1) = c (2 * (finRotate t i).val) := by
      rw [finRotate_val]
      by_cases hi : i.val + 1 < t
      · rw [Nat.mod_eq_of_lt hi]; ring_nf
      · have : i.val + 1 = t := by have := i.2; omega
        rw [this, Nat.mod_self, show 2 * i.val + 1 + 1 = 0 + P by omega, h.per]
    rw [hrot, hrs, hls] at this
    exact this
theorem forest_bound [NeZero m] [NeZero k] :
    ∀ (n : ℕ) (E : Finset (Fin m × Fin k)), E.card = n →
    (∀ t, 2 ≤ t → ∀ (ls : Fin t → Fin m) (rs : Fin t → Fin k), Function.Injective ls →
      Function.Injective rs → ¬ ∀ i, (ls i, rs i) ∈ E ∧ (ls (finRotate t i), rs i) ∈ E) →
    E = ∅ ∨ E.card + 1 ≤ (E.image Prod.fst).card + (E.image Prod.snd).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E hEn hno
  by_cases hE : E = ∅
  · exact Or.inl hE
  right
  have hsub : ∀ E' ⊆ E, (∀ t, 2 ≤ t → ∀ (ls : Fin t → Fin m) (rs : Fin t → Fin k),
      Function.Injective ls → Function.Injective rs →
      ¬ ∀ i, (ls i, rs i) ∈ E' ∧ (ls (finRotate t i), rs i) ∈ E') := by
    intro E' hE' t ht ls rs h1 h2 hall
    exact hno t ht ls rs h1 h2 (fun i => ⟨hE' (hall i).1, hE' (hall i).2⟩)
  by_cases hleafL : ∃ e ∈ E, (E.filter (fun f => f.1 = e.1)).card ≤ 1
  · obtain ⟨e, he, hdeg⟩ := hleafL
    set E' := E.erase e
    have hcard : E'.card + 1 = E.card := Finset.card_erase_add_one he
    have hfst : E'.image Prod.fst ⊆ (E.image Prod.fst).erase e.1 := by
      intro x hx
      simp only [Finset.mem_image, E', Finset.mem_erase] at hx
      obtain ⟨f, ⟨hfe, hf⟩, rfl⟩ := hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ hf⟩
      intro h1
      have hfm : f ∈ E.filter (fun g => g.1 = e.1) := by simp [hf, h1]
      have hem : e ∈ E.filter (fun g => g.1 = e.1) := by simp [he]
      exact hfe (Finset.card_le_one.mp hdeg f hfm e hem)
    have hsnd : E'.image Prod.snd ⊆ E.image Prod.snd :=
      Finset.image_subset_image (Finset.erase_subset _ _)
    have h1 := Finset.card_le_card hfst
    have h2 := Finset.card_le_card hsnd
    have h3 : ((E.image Prod.fst).erase e.1).card + 1 = (E.image Prod.fst).card :=
      Finset.card_erase_add_one (Finset.mem_image_of_mem _ he)
    have h4 : 1 ≤ (E.image Prod.snd).card :=
      Finset.card_pos.mpr ⟨e.2, Finset.mem_image_of_mem _ he⟩
    rcases ih E'.card (by omega) E' rfl (hsub E' (Finset.erase_subset _ _)) with h | h
    · rw [h] at hcard; simp at hcard; omega
    · omega
  by_cases hleafR : ∃ e ∈ E, (E.filter (fun f => f.2 = e.2)).card ≤ 1
  · obtain ⟨e, he, hdeg⟩ := hleafR
    set E' := E.erase e
    have hcard : E'.card + 1 = E.card := Finset.card_erase_add_one he
    have hsnd : E'.image Prod.snd ⊆ (E.image Prod.snd).erase e.2 := by
      intro x hx
      simp only [Finset.mem_image, E', Finset.mem_erase] at hx
      obtain ⟨f, ⟨hfe, hf⟩, rfl⟩ := hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ hf⟩
      intro h1
      have hfm : f ∈ E.filter (fun g => g.2 = e.2) := by simp [hf, h1]
      have hem : e ∈ E.filter (fun g => g.2 = e.2) := by simp [he]
      exact hfe (Finset.card_le_one.mp hdeg f hfm e hem)
    have hfst : E'.image Prod.fst ⊆ E.image Prod.fst :=
      Finset.image_subset_image (Finset.erase_subset _ _)
    have h1 := Finset.card_le_card hfst
    have h2 := Finset.card_le_card hsnd
    have h3 : ((E.image Prod.snd).erase e.2).card + 1 = (E.image Prod.snd).card :=
      Finset.card_erase_add_one (Finset.mem_image_of_mem _ he)
    have h4 : 1 ≤ (E.image Prod.fst).card :=
      Finset.card_pos.mpr ⟨e.1, Finset.mem_image_of_mem _ he⟩
    rcases ih E'.card (by omega) E' rfl (hsub E' (Finset.erase_subset _ _)) with h | h
    · rw [h] at hcard; simp at hcard; omega
    · omega
  exfalso
  push Not at hleafL hleafR
  set T : Fin m → Fin k → Prop := fun l r => (l, r) ∈ E
  have hother : ∀ x y : Vertex m k, TAdj T y x → ∃ z, TAdj T x z ∧ z ≠ y := by
    intro x y hxy
    cases x with
    | inl l =>
      cases y with
      | inl _ => simp [TAdj] at hxy
      | inr r =>
        have hm : (l, r) ∈ E.filter (fun f => f.1 = (l, r).1) := by simpa [T, TAdj] using hxy
        obtain ⟨f, hf, hfne⟩ := Finset.exists_mem_ne (hleafL (l, r) (Finset.mem_filter.mp hm).1) (l, r)
        simp only [Finset.mem_filter] at hf
        refine ⟨.inr f.2, ?_, ?_⟩
        · show (l, f.2) ∈ E
          have : f = (l, f.2) := Prod.ext hf.2 rfl
          rw [← this]; exact hf.1
        · intro h; apply hfne; simp only [Sum.inr.injEq] at h; exact Prod.ext hf.2 h
    | inr r =>
      cases y with
      | inr _ => simp [TAdj] at hxy
      | inl l =>
        have hm : (l, r) ∈ E.filter (fun f => f.2 = (l, r).2) := by simpa [T, TAdj] using hxy
        obtain ⟨f, hf, hfne⟩ := Finset.exists_mem_ne (hleafR (l, r) (Finset.mem_filter.mp hm).1) (l, r)
        simp only [Finset.mem_filter] at hf
        refine ⟨.inl f.1, ?_, ?_⟩
        · show (f.1, r) ∈ E
          have : f = (f.1, r) := Prod.ext rfl hf.2
          rw [← this]; exact hf.1
        · intro h; apply hfne; simp only [Sum.inl.injEq] at h; exact Prod.ext h hf.2
  let nextV : Vertex m k → Vertex m k → Vertex m k := fun x y =>
    if h : ∃ z, TAdj T x z ∧ z ≠ y then Classical.choose h else y
  have hnext : ∀ x y, TAdj T y x → TAdj T x (nextV x y) ∧ nextV x y ≠ y := by
    intro x y hxy
    have hex := hother x y hxy
    simp only [nextV, hex, dite_true]
    exact Classical.choose_spec hex
  obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hE
  let pr : ℕ → Vertex m k × Vertex m k := fun n =>
    (fun p => (p.2, nextV p.2 p.1))^[n] (.inl e0.1, .inr e0.2)
  have hpr : ∀ n, pr (n + 1) = ((pr n).2, nextV (pr n).2 (pr n).1) := fun n =>
    Function.iterate_succ_apply' _ n _
  have hinv : ∀ n, TAdj T (pr n).1 (pr n).2 := by
    intro n
    induction n with
    | zero => show (e0.1, e0.2) ∈ E; simpa using he0
    | succ n ih => rw [hpr]; exact (hnext _ _ ih).1
  let v : ℕ → Vertex m k := fun n => (pr n).1
  have hv1 : ∀ n, v (n + 1) = (pr n).2 := fun n => by simp only [v, hpr]
  obtain ⟨c, P, hc⟩ := pcyc_of_walk T v (fun n => by rw [hv1]; exact hinv n)
    (fun n => by
      rw [hv1, hpr]
      simp only [v]
      rw [← hv1]
      exact (hnext _ _ (by rw [hv1]; exact hinv n)).2)
  obtain ⟨c', hc', hl⟩ := pcyc_left hc
  obtain ⟨t, ht, ls, rs, h1, h2, hall⟩ := cycle_of_pcyc hc' hl
  exact hno t ht ls rs h1 h2 hall
noncomputable def tightSet (w : Fin m → Fin k → ℝ) (a : Fin m → ℝ) : Finset (Fin m × Fin k) :=
  Finset.univ.filter (fun p => TightEdge w a Finset.univ p.1 p.2)
theorem tight_card [NeZero m] [NeZero k] (w : Fin m → Fin k → ℝ) (hw : Generic w) (a : Fin m → ℝ) :
    (tightSet w a).card + 1 ≤ m + k := by
  rcases forest_bound _ (tightSet w a) rfl (fun t ht ls rs h1 h2 hall =>
    tight_cycle_false w hw a t ht ls rs h1 h2
      (fun i => by have := (hall i).1; simpa [tightSet] using this)
      (fun i => by have := (hall i).2; simpa [tightSet] using this)) with h | h
  · rw [h]; simp; have := NeZero.pos m; omega
  · have e1 : ((tightSet w a).image Prod.fst).card ≤ m := by
      simpa using Finset.card_le_univ ((tightSet w a).image Prod.fst)
    have e2 : ((tightSet w a).image Prod.snd).card ≤ k := by
      simpa using Finset.card_le_univ ((tightSet w a).image Prod.snd)
    omega
theorem deg_ge (w : Fin m → Fin k → ℝ) (a : Fin m → ℝ) (A : Assignment m k)
    (hA : TightAssignment w a A) (l : Fin m) :
    load A l ≤ ((tightSet w a).filter (fun p => p.1 = l)).card := by
  unfold load
  apply Finset.card_le_card_of_injOn (fun r => (l, r))
  · intro r hr
    have hr' : A r = l := by simpa using hr
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← hr']; exact hA r
  · intro x _ y _ h; simpa using h
theorem np_inj [NeZero m] [NeZero k] (w : Fin m → Fin k → ℝ) (hw : Generic w) (d d' : Load m)
    (hd : ∑ l, d l = k) (hd' : ∑ l, d' l = k) (hp : firstPositive d = firstPositive d')
    (heq : normalizedPrices w d = normalizedPrices w d') : d = d' := by
  have hk : 1 ≤ k := NeZero.pos k
  have hpos := (fp_spec d (exists_pos_of_sum d hk hd)).1
  have hpos' := (fp_spec d' (exists_pos_of_sum d' hk hd')).1
  set u := removeFirst d with hu_def
  set u' := removeFirst d' with hu'_def
  have hu : ∑ l, u l + 1 = k := by rw [sum_removeFirst d hpos, hd]
  have hu' : ∑ l, u' l + 1 = k := by rw [sum_removeFirst d' hpos', hd']
  set a := normalizedPrices w d
  have hdeg : ∀ l, max (u l) (u' l) + 1 ≤ ((tightSet w a).filter (fun p => p.1 = l)).card := by
    intro l
    have t1 := deg_ge w a _ (tight_np w hw hk d hd l) l
    have t2 := deg_ge w a _ (heq ▸ tight_np w hw hk d' hd' l) l
    rw [load_canonical w _ (by rw [sum_plusUnit]; exact hu), plusUnit_apply, if_pos rfl] at t1
    rw [load_canonical w _ (by rw [sum_plusUnit]; exact hu'), plusUnit_apply, if_pos rfl] at t2
    rw [← hu_def] at t1
    rw [← hu'_def] at t2
    omega
  have hsum : ∑ l, ((tightSet w a).filter (fun p => p.1 = l)).card = (tightSet w a).card :=
    (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm
  have hcard := tight_card w hw a
  have huu : u = u' := by
    by_contra hne
    have hex : ∃ l, u l < u' l := by
      by_contra h
      push Not at h
      apply hne
      have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun l _ => h l)).mp (by omega)
      funext l; exact (this l (Finset.mem_univ _)).symm
    obtain ⟨l1, hl1⟩ := hex
    have hlt : ∑ l, u l < ∑ l, max (u l) (u' l) :=
      Finset.sum_lt_sum (fun l _ => le_max_left _ _) ⟨l1, Finset.mem_univ _, by omega⟩
    have hge : ∑ l, (max (u l) (u' l) + 1) ≤ ∑ l, ((tightSet w a).filter (fun p => p.1 = l)).card :=
      Finset.sum_le_sum (fun l _ => hdeg l)
    rw [Finset.sum_add_distrib, hsum] at hge
    simp at hge
    omega
  rw [← plusUnit_removeFirst_fp d hpos, ← plusUnit_removeFirst_fp d' hpos']
  show plusUnit u (firstPositive d) = plusUnit u' (firstPositive d')
  rw [huu, hp]
end PTSP.B

end
section
namespace PTSP.B
open ProportionalTSP.Exact PTSP
open scoped Classical
variable {m k : ℕ}
theorem newVertex_spec [NeZero m] [NeZero k] (A B : Assignment m k) (j : Fin m)
    (h : ∃ r, B r = j ∧ A r ≠ j) : B (newVertex A B j) = j ∧ A (newVertex A B j) ≠ j := by
  have hs : ((List.finRange k).find? (fun r => decide (B r = j ∧ A r ≠ j))).isSome := by
    rw [List.find?_isSome]
    obtain ⟨r, hr⟩ := h
    exact ⟨r, List.mem_finRange r, by simpa using hr⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
  have := List.find?_some hr
  unfold newVertex
  rw [hr, Option.getD_some]
  simpa using this
theorem rj_spec [NeZero m] [NeZero k] (w : Fin m → Fin k → ℝ) (D : Load m) (hD : ∑ l, D l = k)
    (x : Fin m) (hx : inJ D x) :
    canonical w (plusUnit (removeFirst D) x) (rj (canonical w) D x) = x ∧
      canonical w D (rj (canonical w) D x) ≠ x := by
  have hk : 1 ≤ k := NeZero.pos k
  have hpos := fp_spec D (exists_pos_of_sum D hk hD)
  apply newVertex_spec
  by_contra h
  push Not at h
  have hsB : ∑ l, plusUnit (removeFirst D) x l = k := by
    rw [sum_plusUnit, sum_removeFirst D hpos.1, hD]
  have hle : load (canonical w (plusUnit (removeFirst D) x)) x ≤ load (canonical w D) x := by
    unfold load
    apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact h r hr
  rw [load_canonical w _ hsB, load_canonical w _ hD, plusUnit_apply, if_pos rfl,
    removeFirst_apply, if_neg (ne_of_gt hx.1)] at hle
  omega
theorem climb_succ [NeZero m] [NeZero k] (Ad : Load m → Assignment m k) (D : Load m) (t : ℕ)
    (l : Fin m) :
    climb Ad D (t + 1) l = if inJ D (climb Ad D t l).1 then
      (par Ad D (climb Ad D t l).1, !(climb Ad D t l).2) else climb Ad D t l := rfl
theorem climb_root [NeZero m] [NeZero k] (w : Fin m → Fin k → ℝ) (hw : Generic w) (D : Load m)
    (hD : ∑ l, D l = k) (l : Fin m) : ¬ inJ D (climb (canonical w) D m l).1 := by
  have hk : 1 ≤ k := NeZero.pos k
  have hstuck : ∀ t s, ¬ inJ D (climb (canonical w) D t l).1 →
      climb (canonical w) D (t + s) l = climb (canonical w) D t l := by
    intro t s h
    induction s with
    | zero => rfl
    | succ s ih => rw [← Nat.add_assoc, climb_succ, ih, if_neg h]
  have hiterq : ∀ t, (∀ t' < t, inJ D (climb (canonical w) D t' l).1) →
      (climb (canonical w) D t l).1 = (par (canonical w) D)^[t] l := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro h
      rw [climb_succ, if_pos (h t (by omega))]
      show par (canonical w) D (climb (canonical w) D t l).1 = _
      rw [ih (fun t' ht' => h t' (by omega)), Function.iterate_succ_apply']
  intro hJm
  have hall : ∀ t ≤ m, inJ D (climb (canonical w) D t l).1 := by
    intro t ht
    by_contra h
    have := hstuck t (m - t) h
    rw [Nat.add_sub_cancel' ht] at this
    rw [this] at hJm
    exact h hJm
  have hJ : ∀ t ≤ m, inJ D ((par (canonical w) D)^[t] l) := by
    intro t ht
    rw [← hiterq t (fun t' ht' => hall t' (by omega))]
    exact hall t ht
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (m + 1) => (par (canonical w) D)^[t.val] l) (by simp)
  obtain ⟨a0, b0, hlt, hb0, hab0⟩ : ∃ a0 b0, a0 < b0 ∧ b0 ≤ m ∧
      (par (canonical w) D)^[a0] l = (par (canonical w) D)^[b0] l := by
    have ha2 := a.2
    have hb2 := b.2
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, by omega, heq⟩
    · exact ⟨b, a, h, by omega, heq.symm⟩
  have hz : ∀ s, (par (canonical w) D)^[a0 + s] l =
      (par (canonical w) D)^[a0 + s % (b0 - a0)] l := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      by_cases hs : s < b0 - a0
      · rw [Nat.mod_eq_of_lt hs]
      · have h1 : a0 + s = (s - (b0 - a0)) + b0 := by omega
        have h2 : (par (canonical w) D)^[a0 + s] l =
            (par (canonical w) D)^[a0 + (s - (b0 - a0))] l := by
          rw [h1, Function.iterate_add_apply, ← hab0, ← Function.iterate_add_apply,
            Nat.add_comm (s - (b0 - a0)) a0]
        rw [h2, ih _ (by omega), ← Nat.mod_eq_sub_mod (by omega)]
  have hJz : ∀ s, inJ D ((par (canonical w) D)^[a0 + s] l) := by
    intro s
    rw [hz]
    have := Nat.mod_lt s (show 0 < b0 - a0 by omega)
    exact hJ _ (by omega)
  obtain ⟨lseq, hlseq⟩ : ∃ g : ℕ → Fin m, ∀ i, g i = (par (canonical w) D)^[a0 + i] l :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨rseq, hrseq⟩ : ∃ g : ℕ → Fin k, ∀ i, g i = rj (canonical w) D (lseq i) :=
    ⟨_, fun _ => rfl⟩
  have hsucc : ∀ i, lseq (i + 1) = canonical w D (rseq i) := by
    intro i
    rw [hlseq, ← Nat.add_assoc, Function.iterate_succ_apply', hrseq, hlseq]
    rfl
  have hJl : ∀ i, inJ D (lseq i) := fun i => by rw [hlseq]; exact hJz i
  have hstep : ∀ i, lseq (i + 1) ≠ lseq i := by
    intro i
    rw [hsucc, hrseq]
    exact (rj_spec w D hD _ (hJl i)).2
  have hdet : ∀ i j, rseq i = rseq j → lseq (i + 1) = lseq (j + 1) := by
    intro i j h
    rw [hsucc, hsucc, h]
  obtain ⟨t, a', ht, hla, hl, hr⟩ := dir_window lseq rseq hstep hdet
  obtain ⟨ls, rs, hls, hrs, hlr, hrot⟩ := window_cycle lseq rseq t a' hla hl hr
  apply tight_cycle_false w hw (normalizedPrices w D) t ht ls rs hls hrs
  · intro i
    rw [(hlr i).1, (hlr i).2, hrseq]
    have h1 := tight_np w hw hk D hD (lseq (a' + i)) (rj (canonical w) D (lseq (a' + i)))
    rw [(rj_spec w D hD _ (hJl _)).1] at h1
    exact h1
  · intro i
    rw [hrot i, (hlr i).2, hsucc]
    exact tight_np_self w hw hk D hD (rseq (a' + i))
theorem proper [NeZero m] [NeZero k] (w : Fin m → Fin k → ℝ) (hw : Generic w)
    (U : Finset (Vertex m k)) (D : Load m) (hD : ∑ l, D l = k) (hD2 : ∀ l, D l ≤ 2)
    (hU : Compatible (canonical w D) U)
    (hmax : ∀ d'' : Load m, ∑ l, d'' l = k → (∀ l, d'' l ≤ 2) →
      Compatible (canonical w d'') U → firstPositive d'' ≤ firstPositive D)
    (hmin : ∀ d'' : Load m, ∑ l, d'' l = k → (∀ l, d'' l ≤ 2) →
      Compatible (canonical w d'') U → firstPositive d'' = firstPositive D →
      ∑ j, normalizedPrices w D j ≤ ∑ j, normalizedPrices w d'' j)
    (j : Fin m) (hj : inJ D j)
    (hiff : Sum.inl j ∈ U ↔ Sum.inl (par (canonical w) D j) ∈ U) : False := by
  have hk : 1 ≤ k := NeZero.pos k
  have hpos := fp_spec D (exists_pos_of_sum D hk hD)
  obtain ⟨hpj, hDj⟩ := hj
  obtain ⟨hBr, hAr⟩ := rj_spec w D hD j ⟨hpj, hDj⟩
  obtain ⟨r0, hr0⟩ : ∃ r0, r0 = rj (canonical w) D j := ⟨_, rfl⟩
  rw [← hr0] at hBr hAr
  have hiff' : Sum.inl j ∈ U ↔ Sum.inl (canonical w D r0) ∈ U := by rw [hr0]; exact hiff
  obtain ⟨i, hi⟩ : ∃ i, i = canonical w D r0 := ⟨_, rfl⟩
  rw [← hi] at hiff' hAr
  have hij : i ≠ j := hAr
  obtain ⟨A', hA'⟩ : ∃ A', A' = Function.update (canonical w D) r0 j := ⟨_, rfl⟩
  have hl'' : ∀ l, load A' l + (if i = l then 1 else 0) = D l + (if j = l then 1 else 0) := by
    intro l
    rw [hA', hi]
    have := load_update (canonical w D) r0 j l
    rwa [load_canonical w D hD] at this
  have hDi : 1 ≤ D i := by
    rw [← load_canonical w D hD]
    unfold load
    exact Finset.card_pos.mpr ⟨r0, by simp [hi]⟩
  have hpi : firstPositive D ≤ i := by
    by_contra h
    push Not at h
    have := hpos.2 i h
    omega
  have hsum'' : ∑ l, load A' l = k := sum_load A'
  have hbal'' : ∀ l, load A' l ≤ 2 := by
    intro l
    have h1 := hl'' l
    have h2 := hD2 l
    by_cases hjl : j = l
    · subst hjl
      rw [if_neg hij, if_pos rfl] at h1
      omega
    · rw [if_neg hjl] at h1
      split_ifs at h1 <;> omega
  have hTA : TightAssignment w (normalizedPrices w D) (canonical w D) := tight_np_self w hw hk D hD
  have hTB := tight_np w hw hk D hD j
  have hTA' : TightAssignment w (normalizedPrices w D) A' := by
    intro r
    by_cases hr : r = r0
    · rw [hr, hA', Function.update_self]
      have := hTB r0
      rw [hBr] at this
      exact this
    · rw [hA', Function.update_of_ne hr]
      exact hTA r
  have hA'eq : A' = canonical w (load A') := eq_canonical w hw A' (tight_min w _ A' hTA')
  have hcomp : Compatible (canonical w (load A')) U := by
    rw [← hA'eq]
    intro r
    by_cases hr : r = r0
    · rw [hr, hA', Function.update_self, hU r0, ← hi]
      exact hiff'.symm
    · rw [hA', Function.update_of_ne hr]
      exact hU r
  by_cases hcase : i = firstPositive D ∧ D (firstPositive D) = 1
  · have hz : ∀ l, l ≤ firstPositive D → load A' l = 0 := by
      intro l hl
      have h1 := hl'' l
      have hjl : j ≠ l := by
        intro h
        rw [← h] at hl
        exact absurd hpj (not_lt.mpr hl)
      rw [if_neg hjl] at h1
      rcases lt_or_eq_of_le hl with hl | hl
      · have := hpos.2 l hl
        split_ifs at h1 <;> omega
      · rw [hl] at h1 ⊢
        rw [if_pos hcase.1] at h1
        have := hcase.2
        omega
    have h1 := hmax (load A') hsum'' hbal'' hcomp
    have h2 := (fp_spec (load A') (exists_pos_of_sum (load A') hk hsum'')).1
    have := hz _ h1
    omega
  · have hfp : firstPositive (load A') = firstPositive D := by
      apply fp_eq
      · have h1 := hl'' (firstPositive D)
        have hjp : j ≠ firstPositive D := (ne_of_lt hpj).symm
        rw [if_neg hjp] at h1
        have := hpos.1
        by_cases hip : i = firstPositive D
        · have : D (firstPositive D) ≠ 1 := fun h => hcase ⟨hip, h⟩
          rw [if_pos hip] at h1
          omega
        · rw [if_neg hip] at h1
          omega
      · intro l hl
        have h1 := hl'' l
        have hjl : j ≠ l := by
          intro h
          rw [← h] at hl
          exact absurd (lt_trans hl hpj) (lt_irrefl _)
        rw [if_neg hjl] at h1
        have := hpos.2 l hl
        split_ifs at h1 <;> omega
    have hle := hmin (load A') hsum'' hbal'' hcomp hfp
    have hpt : ∀ j', normalizedPrices w (load A') j' ≤ normalizedPrices w D j' := by
      intro j'
      apply np_le w hk (load A') hsum'' (normalizedPrices w D) (by rw [← hA'eq]; exact hTA')
      rw [hfp]
      exact np_fp w hk D hD
    have hEq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j' _ => hpt j')).mp
      (le_antisymm (Finset.sum_le_sum fun j' _ => hpt j') hle)
    have hnp : normalizedPrices w (load A') = normalizedPrices w D :=
      funext fun j' => hEq j' (Finset.mem_univ _)
    have hdd := np_inj w hw (load A') D hsum'' hD hfp hnp
    have h1 := hl'' j
    rw [hdd, if_neg hij, if_pos rfl] at h1
    omega
theorem climb_inv [NeZero m] [NeZero k] (Ad : Load m → Assignment m k) (D : Load m)
    (U : Finset (Vertex m k)) (l : Fin m)
    (hprop : ∀ j, inJ D j → (Sum.inl j ∈ U ↔ ¬ Sum.inl (par Ad D j) ∈ U)) (t : ℕ) :
    decide (Sum.inl l ∈ U) =
      xor (decide (Sum.inl (climb Ad D t l).1 ∈ U)) (climb Ad D t l).2 := by
  induction t with
  | zero => show decide _ = xor (decide (Sum.inl l ∈ U)) false; simp
  | succ t ih =>
    rw [climb_succ]
    split_ifs with h
    · rw [ih]
      have hp := hprop _ h
      have hdec : decide (Sum.inl (par Ad D (climb Ad D t l).1) ∈ U) =
          !decide (Sum.inl (climb Ad D t l).1 ∈ U) := by
        by_cases h1 : Sum.inl (climb Ad D t l).1 ∈ U
        · have : ¬ Sum.inl (par Ad D (climb Ad D t l).1) ∈ U := hp.mp h1
          simp [h1, this]
        · have : Sum.inl (par Ad D (climb Ad D t l).1) ∈ U := by
            by_contra h2
            exact h1 (hp.mpr h2)
          simp [h1, this]
      show _ = xor (decide (Sum.inl (par Ad D (climb Ad D t l).1) ∈ U)) (!(climb Ad D t l).2)
      rw [hdec]
      generalize decide (Sum.inl (climb Ad D t l).1 ∈ U) = x
      generalize (climb Ad D t l).2 = y
      cases x <;> cases y <;> rfl
    · exact ih
def maskOf (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | L + 1 => maskOf b L + if b L = true then 2 ^ L else 0
theorem maskOf_spec (b : ℕ → Bool) (L : ℕ) :
    maskOf b L < 2 ^ L ∧ ∀ i < L, Nat.testBit (maskOf b L) i = b i := by
  induction L with
  | zero => exact ⟨by simp [maskOf], fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ L ih =>
    obtain ⟨h1, h2⟩ := ih
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    show maskOf b L + (if b L = true then 2 ^ L else 0) < 2 ^ (L + 1) ∧
      ∀ i < L + 1, Nat.testBit (maskOf b L + (if b L = true then 2 ^ L else 0)) i = b i
    cases hb : b L
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero]
      refine ⟨by omega, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact h2 i hi
      · rw [hi, hb]
        exact Nat.testBit_eq_false_of_lt h1
    · simp only [if_true]
      refine ⟨by omega, fun i hi => ?_⟩
      rw [Nat.add_comm]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · rw [Nat.testBit_two_pow_add_gt hi]
        exact h2 i hi
      · rw [hi, hb, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt h1]
        rfl
theorem genSet_eq [NeZero m] [NeZero k] (w : Fin m → Fin k → ℝ) (hw : Generic w) (D : Load m)
    (hD : ∑ l, D l = k) (U : Finset (Vertex m k)) (hDU : Compatible (canonical w D) U)
    (hprop : ∀ j, inJ D j → (Sum.inl j ∈ U ↔ ¬ Sum.inl (par (canonical w) D j) ∈ U)) :
    genSet (canonical w) D
      (maskOf (fun i => decide (Sum.inl ((rootList D).getD i 0) ∈ U)) (rootList D).length) = U := by
  set b : ℕ → Bool := fun i => decide (Sum.inl ((rootList D).getD i 0) ∈ U) with hb
  have hcol : ∀ l, color (canonical w) D (maskOf b (rootList D).length) l =
      decide (Sum.inl l ∈ U) := by
    intro l
    have hroot := climb_root w hw D hD l
    have hmem : (climb (canonical w) D m l).1 ∈ rootList D := by
      simp [rootList, hroot]
    have hidx : (rootList D).idxOf (climb (canonical w) D m l).1 < (rootList D).length :=
      List.idxOf_lt_length_iff.mpr hmem
    show xor (Nat.testBit (maskOf b (rootList D).length)
      ((rootList D).idxOf (climb (canonical w) D m l).1)) (climb (canonical w) D m l).2 = _
    rw [(maskOf_spec b _).2 _ hidx, climb_inv (canonical w) D U l hprop m, hb]
    simp only
    rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx]
  ext v
  cases v with
  | inl l =>
    simp only [genSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcol]
    simp
  | inr r =>
    simp only [genSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcol, hDU r]
    simp
end PTSP.B
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
theorem coverage_pf {m k : ℕ} [NeZero m] [NeZero k] (hkm : k ≤ m)
    (w : Fin m → Fin k → ℝ) (hw : Generic w) (d : Load m) (hd : FeasBal k d)
    (U : Finset (Vertex m k)) (hU : Compatible (canonical w d) U) :
    U ∈ family (canonical w) := by
  obtain ⟨hdsum, hd2⟩ := hd
  set S : Finset (Fin m → Fin 3) :=
    (balLoads m k).filter (fun e => Compatible (canonical w (toLoad e)) U) with hSdef
  have hS : ∀ e ∈ S, ∑ l, toLoad e l = k ∧ (∀ l, toLoad e l ≤ 2) ∧
      Compatible (canonical w (toLoad e)) U := by
    intro e he
    rw [hSdef, Finset.mem_filter] at he
    refine ⟨?_, fun l => ?_, he.2⟩
    · have := he.1
      simp only [balLoads, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    · have := (e l).2
      show (e l : ℕ) ≤ 2
      omega
  have hmk : ∀ d'' : Load m, ∑ l, d'' l = k → (∀ l, d'' l ≤ 2) →
      Compatible (canonical w d'') U → ∃ e ∈ S, toLoad e = d'' := by
    intro d'' h1 h2 h3
    refine ⟨fun l => ⟨d'' l, by have := h2 l; omega⟩, ?_, rfl⟩
    rw [hSdef, Finset.mem_filter]
    refine ⟨?_, h3⟩
    simp only [balLoads, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h1
  obtain ⟨e0, he0, -⟩ := hmk d hdsum hd2 hU
  obtain ⟨e1, he1, hmax1⟩ := S.exists_max_image (fun e => firstPositive (toLoad e)) ⟨e0, he0⟩
  obtain ⟨e2, he2, hmin2⟩ := (S.filter (fun e => firstPositive (toLoad e) =
      firstPositive (toLoad e1))).exists_min_image
      (fun e => ∑ j, normalizedPrices w (toLoad e) j)
      ⟨e1, Finset.mem_filter.mpr ⟨he1, rfl⟩⟩
  have he2S : e2 ∈ S := (Finset.mem_filter.mp he2).1
  have he2fp : firstPositive (toLoad e2) = firstPositive (toLoad e1) :=
    (Finset.mem_filter.mp he2).2
  obtain ⟨hDs, hD2, hDU⟩ := hS e2 he2S
  have hprop : ∀ j, inJ (toLoad e2) j →
      (Sum.inl j ∈ U ↔ ¬ Sum.inl (par (canonical w) (toLoad e2) j) ∈ U) := by
    intro j hj
    have hF := B.proper w hw U (toLoad e2) hDs hD2 hDU
      (fun d'' h1 h2 h3 => by
        obtain ⟨e, he, rfl⟩ := hmk d'' h1 h2 h3
        rw [he2fp]
        exact hmax1 e he)
      (fun d'' h1 h2 h3 h4 => by
        obtain ⟨e, he, rfl⟩ := hmk d'' h1 h2 h3
        exact hmin2 e (Finset.mem_filter.mpr ⟨he, h4.trans he2fp⟩))
      j hj
    constructor
    · intro ha hb
      exact hF ⟨fun _ => hb, fun _ => ha⟩
    · intro hnb
      by_contra ha
      exact hF ⟨fun h => absurd h ha, fun h => absurd h hnb⟩
  have hgen := B.genSet_eq w hw (toLoad e2) hDs U hDU hprop
  simp only [family, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  refine ⟨e2, (Finset.mem_filter.mp he2S).1, _, (B.maskOf_spec _ _).1, hgen⟩
end PTSP

end
section
namespace PTSP.L25
open ProportionalTSP.Exact
open scoped Classical
variable {m k : ℕ}
theorem finRotate_val (t : ℕ) (i : Fin t) : ((finRotate t) i).val = (i.val + 1) % t := by
  rw [finRotate_apply]; simp [Fin.val_add]
theorem adj_isLeft {w : Fin m → Fin k → ℝ} {a : Fin m → ℝ} {x y : Vertex m k}
    (h : (tightGraph w a).Adj x y) : y.isLeft = !x.isLeft := by
  cases x <;> cases y <;> simp_all [tightGraph]
theorem isLeft_getVert {w : Fin m → Fin k → ℝ} {a : Fin m → ℝ} {l0 : Fin m}
    (c : (tightGraph w a).Walk (Sum.inl l0) (Sum.inl l0)) :
    ∀ i, i ≤ c.length → (c.getVert i).isLeft = decide (i % 2 = 0) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [adj_isLeft (c.adj_getVert_succ (by omega)), ih (by omega)]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have : (i + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (i + 1) % 2 = 0 := by omega
      simp [h, this]
theorem tight_eq {w : Fin m → Fin k → ℝ} {a : Fin m → ℝ} {l l' : Fin m} {r : Fin k}
    (h1 : (tightGraph w a).Adj (Sum.inl l) (Sum.inr r))
    (h2 : (tightGraph w a).Adj (Sum.inr r) (Sum.inl l')) :
    w l r - w l' r = a l' - a l := by
  simp only [tightGraph, TightEdge] at h1 h2
  have := h1.2 l' (Finset.mem_univ _)
  have := h2.2 l (Finset.mem_univ _)
  linarith
theorem no_cycle_inl {w : Fin m → Fin k → ℝ} (hw : Generic w) (a : Fin m → ℝ) (hk : 1 ≤ k)
    [NeZero m] {l0 : Fin m}
    (c : (tightGraph w a).Walk (Sum.inl l0) (Sum.inl l0)) (hc : c.IsCycle) : False := by
  set n := c.length with hn
  have h3 := hc.three_le_length
  have hpar := isLeft_getVert c
  have hev : n % 2 = 0 := by
    have := hpar n le_rfl
    rw [hn, c.getVert_length] at this
    simpa using this.symm
  obtain ⟨t, ht⟩ : ∃ t, n = 2 * t := ⟨n / 2, by omega⟩
  have ht2 : 2 ≤ t := by omega
  let fl : Vertex m k → Fin m := Sum.elim id (fun _ => 0)
  let fr : Vertex m k → Fin k := Sum.elim (fun _ => ⟨0, hk⟩) id
  have hL : ∀ j, j ≤ n → j % 2 = 0 → c.getVert j = Sum.inl (fl (c.getVert j)) := by
    intro j hj he
    have := hpar j hj
    rcases hv : c.getVert j with x | x
    · rfl
    · rw [hv] at this; simp [he] at this
  have hR : ∀ j, j ≤ n → j % 2 = 1 → c.getVert j = Sum.inr (fr (c.getVert j)) := by
    intro j hj he
    have := hpar j hj
    rcases hv : c.getVert j with x | x
    · rw [hv] at this; simp [he] at this
    · rfl
  let ls : Fin t → Fin m := fun i => fl (c.getVert (2 * i.val))
  let rs : Fin t → Fin k := fun i => fr (c.getVert (2 * i.val + 1))
  have hinj := hc.getVert_injOn'
  have hls : Function.Injective ls := by
    intro i j hij
    have e : c.getVert (2 * i.val) = c.getVert (2 * j.val) := by
      rw [hL (2 * i.val) (by omega) (by omega), hL (2 * j.val) (by omega) (by omega)]
      exact congrArg Sum.inl hij
    have := hinj (show 2 * i.val ≤ c.length - 1 by omega)
      (show 2 * j.val ≤ c.length - 1 by omega) e
    exact Fin.ext (by omega)
  have hrs : Function.Injective rs := by
    intro i j hij
    have e : c.getVert (2 * i.val + 1) = c.getVert (2 * j.val + 1) := by
      rw [hR (2 * i.val + 1) (by omega) (by omega), hR (2 * j.val + 1) (by omega) (by omega)]
      exact congrArg Sum.inr hij
    have := hinj (show 2 * i.val + 1 ≤ c.length - 1 by omega)
      (show 2 * j.val + 1 ≤ c.length - 1 by omega) e
    exact Fin.ext (by omega)
  apply hw t ht2 ls rs hls hrs
  have key : ∀ i : Fin t, w (ls i) (rs i) - w (ls (finRotate t i)) (rs i)
      = a (ls (finRotate t i)) - a (ls i) := by
    intro i
    have hnext : c.getVert (2 * (finRotate t i).val) = c.getVert (2 * i.val + 2) := by
      rw [finRotate_val]
      by_cases hlast : i.val + 1 = t
      · rw [hlast, Nat.mod_self, show 2 * i.val + 2 = c.length by omega, c.getVert_length,
          Nat.mul_zero, c.getVert_zero]
      · rw [Nat.mod_eq_of_lt (by omega)]; ring_nf
    apply tight_eq (r := rs i)
    · have := c.adj_getVert_succ (i := 2 * i.val) (by omega)
      rwa [hL (2 * i.val) (by omega) (by omega), hR (2 * i.val + 1) (by omega) (by omega)]
        at this
    · have := c.adj_getVert_succ (i := 2 * i.val + 1) (by omega)
      rw [hR (2 * i.val + 1) (by omega) (by omega), show 2 * i.val + 1 + 1 = 2 * i.val + 2 by ring,
        ← hnext, hL (2 * (finRotate t i).val) (by omega) (by omega)] at this
      exact this
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_sub_distrib,
    Equiv.sum_comp (finRotate t) (fun i => a (ls i)), sub_self]
theorem main {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (hkm : k ≤ m)
    (w : Fin m → Fin k → ℝ) (hw : Generic w) (a : Fin m → ℝ) :
    (tightGraph w a).IsAcyclic := by
  intro v c hc
  rcases v with l0 | r0
  · exact no_cycle_inl hw a hk c hc
  · have hadj := c.adj_getVert_succ (i := 0) (by have := hc.three_le_length; omega)
    rw [c.getVert_zero] at hadj
    obtain ⟨l, hl⟩ : ∃ l, c.getVert (0 + 1) = Sum.inl l := by
      rcases hv : c.getVert (0 + 1) with x | x
      · exact ⟨x, rfl⟩
      · rw [hv] at hadj; simp [tightGraph] at hadj
    have hmem : Sum.inl l ∈ c.support := hl ▸ c.getVert_mem_support _
    exact no_cycle_inl hw a hk (c.rotate _ hmem) (hc.rotate hmem)
end PTSP.L25

end
section
namespace PTSP.L29
open ProportionalTSP.Exact
open scoped Classical
variable {m k : ℕ}
theorem adj_lr [NeZero m] (w : Fin m → Fin k → ℝ) (S : Finset (Fin m)) (u : Load m) (l : S)
    (r : Fin k) : (neighboringTree w S u).Adj (.inl l) (.inr r) ↔
      ∃ j ∈ S, canonical w (plusUnit u j) r = l.val := Iff.rfl
theorem adj_rl [NeZero m] (w : Fin m → Fin k → ℝ) (S : Finset (Fin m)) (u : Load m) (l : S)
    (r : Fin k) : (neighboringTree w S u).Adj (.inr r) (.inl l) ↔
      ∃ j ∈ S, canonical w (plusUnit u j) r = l.val := Iff.rfl
theorem not_adj_ll [NeZero m] (w : Fin m → Fin k → ℝ) (S : Finset (Fin m)) (u : Load m)
    (l l' : S) : ¬ (neighboringTree w S u).Adj (.inl l) (.inl l') := fun h => h
theorem not_adj_rr [NeZero m] (w : Fin m → Fin k → ℝ) (S : Finset (Fin m)) (u : Load m)
    (r r' : Fin k) : ¬ (neighboringTree w S u).Adj (.inr r) (.inr r') := fun h => h
theorem card_filter_mem (A : Assignment m k) (C : Finset (Fin m)) :
    (Finset.univ.filter (fun r => A r ∈ C)).card = ∑ l ∈ C, load A l := by
  rw [Finset.card_eq_sum_card_fiberwise (f := A) (s := Finset.univ.filter (fun r => A r ∈ C))
    (t := C) (fun r hr => (Finset.mem_filter.1 hr).2)]
  apply Finset.sum_congr rfl
  intro l hl
  unfold load
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨h ▸ hl, h⟩
theorem sum_plus (u : Load m) (j : Fin m) (C : Finset (Fin m)) :
    ∑ l ∈ C, plusUnit u j l = ∑ l ∈ C, u l + if j ∈ C then 1 else 0 := by
  simp only [PTSP.B.plusUnit_apply, Finset.sum_add_distrib, Finset.sum_ite_eq']
theorem exists_parent {V : Type} {G : SimpleGraph V} (hG : G.Connected) (root v : V)
    (hne : v ≠ root) : ∃ y, G.Adj v y ∧ G.dist root y + 1 = G.dist root v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v root
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ y _ h q =>
    refine ⟨y, h, ?_⟩
    have h1 := SimpleGraph.dist_le q
    obtain ⟨q', hq'⟩ := hG.exists_walk_length_eq_dist y root
    have h2 := SimpleGraph.dist_le (SimpleGraph.Walk.cons h q')
    simp only [SimpleGraph.Walk.length_cons] at hp h2
    rw [SimpleGraph.dist_comm (u := root), SimpleGraph.dist_comm (u := root)]
    omega
section
variable [NeZero m] (w : Fin m → Fin k → ℝ) (S : Finset (Fin m)) (u : Load m)
theorem load_A (hu1 : ∑ l, u l + 1 = k) (j : Fin m) :
    load (canonical w (plusUnit u j)) = plusUnit u j :=
  PTSP.B.load_canonical w _ (by rw [PTSP.B.sum_plusUnit]; exact hu1)
theorem mem_S (hsupp : ∀ l, l ∉ S → u l = 0) (hu1 : ∑ l, u l + 1 = k) (j : Fin m) (hj : j ∈ S)
    (r : Fin k) : canonical w (plusUnit u j) r ∈ S := by
  by_contra h
  have h1 : 0 < load (canonical w (plusUnit u j)) (canonical w (plusUnit u j) r) := by
    unfold load; exact Finset.card_pos.2 ⟨r, by simp⟩
  rw [load_A w u hu1, PTSP.B.plusUnit_apply, hsupp _ h, if_neg (fun e => h (by rw [e]; exact hj))] at h1
  omega
theorem adj_iff (hw : Generic w) (hu1 : ∑ l, u l + 1 = k) (l : S) (r : Fin k) :
    (neighboringTree w S u).Adj (.inl l) (.inr r) ↔ canonical w (plusUnit u l.val) r = l.val := by
  rw [adj_lr]
  constructor
  · rintro ⟨j, _, h⟩
    by_cases hjl : j = l.val
    · rw [← hjl] at h ⊢; exact h
    · exact PTSP.B.RP w hw u hu1 l.val j (fun e => hjl e.symm) r h
  · intro h; exact ⟨l.val, l.2, h⟩
theorem acyclic (hw : Generic w) (hu1 : ∑ l, u l + 1 = k) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (neighboringTree w S u).IsAcyclic := by
  let f : (S ⊕ Fin k) → Vertex m k := Sum.map Subtype.val id
  have hf : Function.Injective f :=
    Function.Injective.sumMap Subtype.val_injective Function.injective_id
  let φ : neighboringTree w S u →g tightGraph w (PTSP.B.au w u) :=
    { toFun := f
      map_rel' := by
        rintro (l | r) (l' | r') h
        · exact (not_adj_ll w S u _ _ h).elim
        · obtain ⟨j, _, hjr⟩ := h
          show TightEdge w (PTSP.B.au w u) Finset.univ l.val r'
          rw [← hjr]; exact PTSP.B.tight_au w hw u hu1 j r'
        · obtain ⟨j, _, hjr⟩ := h
          show TightEdge w (PTSP.B.au w u) Finset.univ l'.val r
          rw [← hjr]; exact PTSP.B.tight_au w hw u hu1 j r
        · exact (not_adj_rr w S u _ _ h).elim }
  exact SimpleGraph.IsAcyclic.comap φ hf (PTSP.L25.main hk hkm w hw _)
theorem connected (hsupp : ∀ l, l ∉ S → u l = 0) (hu1 : ∑ l, u l + 1 = k) :
    (neighboringTree w S u).Connected := by
  set T := neighboringTree w S u with hT
  by_cases hS : S.Nonempty
  · obtain ⟨j0, hj0⟩ := hS
    have hreach : ∀ j (hj : j ∈ S), T.Reachable (.inl ⟨j0, hj0⟩) (.inl ⟨j, hj⟩) := by
      intro j hj
      by_contra hn
      let C : Finset (Fin m) :=
        S.filter (fun l => ∃ h : l ∈ S, T.Reachable (.inl ⟨j0, hj0⟩) (.inl ⟨l, h⟩))
      let R : Finset (Fin k) :=
        Finset.univ.filter (fun r => T.Reachable (.inl ⟨j0, hj0⟩) (.inr r))
      have key : ∀ j' ∈ S, R.card = ∑ l ∈ C, plusUnit u j' l := by
        intro j' hj'
        have hR : R = Finset.univ.filter (fun r => canonical w (plusUnit u j') r ∈ C) := by
          ext r
          simp only [R, C, Finset.mem_filter, Finset.mem_univ, true_and]
          have hm := mem_S w S u hsupp hu1 j' hj' r
          have hadj : T.Adj (.inr r) (.inl ⟨_, hm⟩) := ⟨j', hj', rfl⟩
          constructor
          · intro h; exact ⟨hm, hm, h.trans hadj.reachable⟩
          · rintro ⟨_, _, h⟩; exact h.trans hadj.symm.reachable
        rw [hR, card_filter_mem, load_A w u hu1]
      have h1 := key j0 hj0
      have h2 := key j hj
      rw [sum_plus] at h1 h2
      have hj0C : j0 ∈ C := by
        simp only [C, Finset.mem_filter]; exact ⟨hj0, hj0, SimpleGraph.Reachable.refl _⟩
      have hjC : j ∉ C := by
        simp only [C, Finset.mem_filter, not_and]
        rintro _ ⟨_, h⟩; exact hn h
      rw [if_pos hj0C] at h1
      rw [if_neg hjC] at h2
      omega
    have hall : ∀ x, T.Reachable (.inl ⟨j0, hj0⟩) x := by
      rintro (⟨j, hj⟩ | r)
      · exact hreach j hj
      · have hm := mem_S w S u hsupp hu1 j0 hj0 r
        have hadj : T.Adj (.inl ⟨_, hm⟩) (.inr r) := ⟨j0, hj0, rfl⟩
        exact (hreach _ hm).trans hadj.reachable
    rw [SimpleGraph.connected_iff]
    exact ⟨fun x y => (hall x).symm.trans (hall y), ⟨.inl ⟨j0, hj0⟩⟩⟩
  · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hS
    have hu0 : ∑ l, u l = 0 :=
      Finset.sum_eq_zero (fun l _ => hsupp l (by rw [hS0]; exact Finset.notMem_empty l))
    have hk1 : k = 1 := by omega
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨.inr ⟨0, by omega⟩⟩⟩
    rintro (⟨l, hl⟩ | r) (⟨l', hl'⟩ | r')
    · exact absurd hl (by rw [hS0]; exact Finset.notMem_empty l)
    · exact absurd hl (by rw [hS0]; exact Finset.notMem_empty l)
    · exact absurd hl' (by rw [hS0]; exact Finset.notMem_empty l')
    · have : r = r' := Fin.ext (by omega)
      rw [this]
theorem degree_eq (hw : Generic w) (hu1 : ∑ l, u l + 1 = k) (l : S) :
    (neighboringTree w S u).degree (.inl l) = u l.val + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hN : (neighboringTree w S u).neighborFinset (.inl l) =
      (Finset.univ.filter (fun r => canonical w (plusUnit u l.val) r = l.val)).map
        Function.Embedding.inr := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    rcases x with l' | r
    · simp only [Finset.mem_map, Function.Embedding.inr_apply, reduceCtorEq, and_false,
        exists_false, iff_false]
      exact not_adj_ll w S u _ _
    · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right]
      exact adj_iff w S u hw hu1 l r
  rw [hN, Finset.card_map]
  have := congrFun (load_A w u hu1 l.val) l.val
  rw [PTSP.B.plusUnit_apply, if_pos rfl] at this
  exact this
theorem part4 (hw : Generic w) (hu1 : ∑ l, u l + 1 = k) (i j : Fin m) (hij : i ≠ j) :
    (∀ r, canonical w (plusUnit u j) r = i → canonical w (plusUnit u i) r = i) ∧
    ∃! r, canonical w (plusUnit u i) r = i ∧ canonical w (plusUnit u j) r ≠ i := by
  refine ⟨fun r h => PTSP.B.RP w hw u hu1 i j hij r h, ?_⟩
  set P := Finset.univ.filter (fun r => canonical w (plusUnit u i) r = i) with hPdef
  set Q := Finset.univ.filter (fun r => canonical w (plusUnit u j) r = i) with hQdef
  have hQP : Q ⊆ P := by
    intro r
    simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and]
    exact PTSP.B.RP w hw u hu1 i j hij r
  have hP : P.card = u i + 1 := by
    have := congrFun (load_A w u hu1 i) i
    rw [PTSP.B.plusUnit_apply, if_pos rfl] at this
    exact this
  have hQ : Q.card = u i := by
    have := congrFun (load_A w u hu1 j) i
    rw [PTSP.B.plusUnit_apply, if_neg hij] at this
    exact this
  have hd : (P \ Q).card = 1 := by rw [Finset.card_sdiff_of_subset hQP]; omega
  obtain ⟨r0, hr0⟩ := Finset.card_eq_one.1 hd
  refine ⟨r0, ?_, ?_⟩
  · have : r0 ∈ P \ Q := by rw [hr0]; exact Finset.mem_singleton_self _
    simpa [P, Q] using this
  · intro r hr
    have : r ∈ P \ Q := by simpa [P, Q] using hr
    rw [hr0] at this
    exact Finset.mem_singleton.1 this
theorem part3 (hw : Generic w) (hu1 : ∑ l, u l + 1 = k)
    (hT : (neighboringTree w S u).Connected) (j : S) (r : Fin k) :
    ∃ l : S, canonical w (plusUnit u j.val) r = l.val ∧
      RootParent (neighboringTree w S u) (.inl j) (.inr r) (.inl l) := by
  set T := neighboringTree w S u with hTdef
  have hpar : ∀ r : Fin k, ∃ l : S, T.Adj (.inr r) (.inl l) ∧
      T.dist (.inl j) (.inl l) + 1 = T.dist (.inl j) (.inr r) := by
    intro r
    obtain ⟨y, hy, hd⟩ := exists_parent hT (.inl j) (.inr r) (by simp)
    rcases y with l | r'
    · exact ⟨l, hy, hd⟩
    · exact (not_adj_rr w S u _ _ hy).elim
  choose Bf hBf using hpar
  let B' : Assignment m k := fun r => (Bf r).val
  have hBA : ∀ r, canonical w (plusUnit u (Bf r).val) r = (Bf r).val :=
    fun r => (adj_iff w S u hw hu1 (Bf r) r).1 (hBf r).1.symm
  have htight : TightAssignment w (PTSP.B.au w u) B' := by
    intro r
    obtain ⟨j', _, h⟩ := (hBf r).1
    show TightEdge _ _ _ (Bf r).val r
    rw [← h]; exact PTSP.B.tight_au w hw u hu1 j' r
  have hsubP : ∀ l, Finset.univ.filter (fun r => B' r = l) ⊆
      Finset.univ.filter (fun r => canonical w (plusUnit u l) r = l) := by
    intro l r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    have := hBA r
    simp only [B'] at h
    rw [h] at this
    exact this
  have hcardP : ∀ l, (Finset.univ.filter (fun r => canonical w (plusUnit u l) r = l)).card =
      u l + 1 := by
    intro l
    have := congrFun (load_A w u hu1 l) l
    rw [PTSP.B.plusUnit_apply, if_pos rfl] at this
    exact this
  have hle : ∀ l, load B' l ≤ plusUnit u j l := by
    intro l
    rw [PTSP.B.plusUnit_apply]
    by_cases hl : l ∈ S
    · by_cases hlj : l = j.val
      · rw [if_pos hlj]
        have := Finset.card_le_card (hsubP l)
        rw [hcardP] at this
        exact this
      · rw [if_neg hlj]
        have hne : (Sum.inl ⟨l, hl⟩ : S ⊕ Fin k) ≠ .inl j := by
          intro e; apply hlj; have := Sum.inl.inj e; rw [← this]
        obtain ⟨y, hy, hd⟩ := exists_parent hT (.inl j) (.inl ⟨l, hl⟩) hne
        rcases y with l' | p
        · exact (not_adj_ll w S u _ _ hy).elim
        · have hp : canonical w (plusUnit u l) p = l := (adj_iff w S u hw hu1 ⟨l, hl⟩ p).1 hy
          have hBp : B' p ≠ l := by
            intro e
            have e' : Bf p = ⟨l, hl⟩ := Subtype.ext e
            have := (hBf p).2
            rw [e'] at this
            omega
          have hsub : Finset.univ.filter (fun r => B' r = l) ⊆
              (Finset.univ.filter (fun r => canonical w (plusUnit u l) r = l)).erase p := by
            intro r hr
            rw [Finset.mem_erase]
            refine ⟨?_, hsubP l hr⟩
            rintro rfl
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            exact hBp hr
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (by simp [hp]), hcardP] at this
          unfold load
          omega
    · have h0 : load B' l = 0 := by
        unfold load
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _ h
        exact hl (h ▸ (Bf r).2)
      omega
  have hsumeq : ∑ l, load B' l = ∑ l, plusUnit u j l := by
    rw [PTSP.B.sum_load, PTSP.B.sum_plusUnit, hu1]
  have hload : load B' = plusUnit u j := by
    funext l
    exact (Finset.sum_eq_sum_iff_of_le (fun l _ => hle l)).1 hsumeq l (Finset.mem_univ _)
  have hmin : MinimumAssignment w (plusUnit u j) B' := hload ▸ PTSP.B.tight_min w _ B' htight
  have heq : B' = canonical w (plusUnit u j) :=
    PTSP.B.min_unique w hw _ _ _ hmin
      (PTSP.B.canonical_min w _ (by rw [PTSP.B.sum_plusUnit]; exact hu1))
  refine ⟨Bf r, ?_, (hBf r).1, (hBf r).2⟩
  rw [← heq]
end
theorem main {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (hkm : k ≤ m)
    (w : Fin m → Fin k → ℝ) (hw : Generic w)
    (S : Finset (Fin m)) (u : Load m)
    (hsupp : ∀ l, l ∉ S → u l = 0) (hu : ∑ l, u l = k - 1) :
    (neighboringTree w S u).IsTree ∧
    (∀ l : S, (neighboringTree w S u).degree (.inl l) = u l.val + 1) ∧
    (∀ j : S, ∀ r : Fin k, ∃ l : S,
      canonical w (plusUnit u j.val) r = l.val ∧
      RootParent (neighboringTree w S u) (.inl j) (.inr r) (.inl l)) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∀ r, canonical w (plusUnit u j) r = i → canonical w (plusUnit u i) r = i) ∧
      ∃! r, canonical w (plusUnit u i) r = i ∧ canonical w (plusUnit u j) r ≠ i) := by
  have hu1 : ∑ l, u l + 1 = k := by omega
  have hconn := connected w S u hsupp hu1
  exact ⟨⟨hconn, acyclic w S u hw hu1 hk hkm⟩, degree_eq w S u hw hu1,
    fun j r => part3 w S u hw hu1 hconn j r,
    fun i _ j _ hij => part4 w u hw hu1 i j hij⟩
end PTSP.L29

end
open ProportionalTSP.Exact
open scoped Classical
theorem solution {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (hkm : k ≤ m)
    (w : Fin m → Fin k → ℝ) (hw : Generic w)
    (S : Finset (Fin m)) (u : Load m)
    (hsupp : ∀ l, l ∉ S → u l = 0) (hu : ∑ l, u l = k - 1) :
    (neighboringTree w S u).IsTree ∧
    (∀ l : S, (neighboringTree w S u).degree (.inl l) = u l.val + 1) ∧
    (∀ j : S, ∀ r : Fin k, ∃ l : S,
      canonical w (plusUnit u j.val) r = l.val ∧
      RootParent (neighboringTree w S u) (.inl j) (.inr r) (.inl l)) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∀ r, canonical w (plusUnit u j) r = i → canonical w (plusUnit u i) r = i) ∧
      ∃! r, canonical w (plusUnit u i) r = i ∧ canonical w (plusUnit u j) r ≠ i) :=
  PTSP.L29.main hk hkm w hw S u hsupp hu

