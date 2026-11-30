-- Prove2me | solution 1 for RecGaussColoring.Main.DN.alg_ram
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:38:06.968706+00:00
-- url     : https://prove2.me/submissions/12795397-d9d9-471f-a694-0c41c4acf607

import Mathlib
import Definitions.hex_58.hex_f6.Def_KCF_RAM_Lib
import Definitions.hex_14.hex_48.Def_KCF_RAM_Prologue
import Definitions.hex_22.hex_a6.Def_Cslib_254e30e_Computability_Machines_Turing_MultiTape_Deterministic
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_a2.hex_96.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_IntBinary
import Definitions.hex_02.hex_8c.Def_KCF_RAM_Emit
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.Basic
import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists
import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
import Definitions.hex_94.hex_65.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimeListToBits
section DNAp1
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM
def sq : List St → St
  | [] => .skip
  | s :: l => .seq s (sq l)
theorem wp_sq (W : ℕ) : ∀ (l : List St) (Q : (ℕ → ℤ) → Prop),
    wp W (sq l) Q = l.foldr (fun s Q => wp W s Q) Q
  | [], _ => rfl
  | s :: l, Q => by simp only [sq, wp, List.foldr_cons, wp_sq W l Q]
theorem dok_sq : ∀ (l : List St), (∀ s ∈ l, s.dok = true) → (sq l).dok = true
  | [], _ => rfl
  | s :: l, h => by
    simp only [sq, St.dok, Bool.and_eq_true]
    exact ⟨h s (by simp), dok_sq l (fun t ht => h t (by simp [ht]))⟩
def chain (x : ℕ) (f : ℕ → St) : ℕ → ℕ → St
  | _, 0 => .skip
  | lo, n + 1 => St.ifEq (.v x) (.c (lo : ℤ)) (f lo) (chain x f (lo + 1) n)
theorem dok_chain (x : ℕ) (f : ℕ → St) (hf : ∀ v, (f v).dok = true) :
    ∀ n lo, (chain x f lo n).dok = true
  | 0, _ => rfl
  | n + 1, lo => by
    simp [chain, St.ifEq, St.dok, Ex.depth, hf, dok_chain x f hf n (lo + 1)]
theorem wp_chain {W : ℕ} (x : ℕ) (f : ℕ → St) (Q : (ℕ → ℤ) → Prop) :
    ∀ n lo j (σ : ℕ → ℤ), 16 ≤ x → σ x = ((lo + j : ℕ) : ℤ) → j < n → lo + n < 2 ^ W →
      wp W (f (lo + j)) Q σ → wp W (chain x f lo n) Q σ
  | 0, _, _, _, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, lo, j, σ, hx, hσ, hj, hW, h => by
    have hlo : ((lo : ℤ)).natAbs < 2 ^ W := by simp; omega
    simp only [chain, St.ifEq, wp, Ex.ok, Ex.eval]
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · refine ⟨hx, hlo, fun _ => ⟨hlo, hx, fun _ => ?_, fun h' => absurd (by rw [hσ]; simp) h'⟩, fun h' =>
        absurd (by rw [hσ]; simp) h'⟩
      simpa using h
    · refine ⟨hx, hlo, fun h' => absurd h' (by rw [hσ]; push_cast; omega), fun _ => ?_⟩
      exact wp_chain x f Q n (lo + 1) (j - 1) σ hx (by rw [hσ]; push_cast; omega) (by omega)
        (by omega) (by rw [show lo + 1 + (j - 1) = lo + j by omega]; exact h)
def disp : List (ℕ × ℕ) → (List ℕ → St) → St
  | [], f => f []
  | (x, b) :: rest, f => chain x (fun v => disp rest (fun vs => f (v :: vs))) 0 b
theorem dok_disp : ∀ (xs : List (ℕ × ℕ)) (f : List ℕ → St), (∀ vs, (f vs).dok = true) →
    (disp xs f).dok = true
  | [], _, h => h []
  | (x, b) :: rest, f, h => dok_chain x _ (fun v => dok_disp rest _ (fun vs => h (v :: vs))) b 0
theorem wp_disp {W : ℕ} (Q : (ℕ → ℤ) → Prop) (σ : ℕ → ℤ) :
    ∀ (xs : List (ℕ × ℕ)) (f : List ℕ → St) (vals : List ℕ),
      List.Forall₂ (fun (p : ℕ × ℕ) (v : ℕ) => 16 ≤ p.1 ∧ σ p.1 = (v : ℤ) ∧ v < p.2 ∧ p.2 < 2 ^ W) xs vals →
      wp W (f vals) Q σ → wp W (disp xs f) Q σ
  | [], f, vals, h, hw => by cases h; exact hw
  | (x, b) :: rest, f, vals, h, hw => by
    cases h with
    | cons h1 h2 =>
      rename_i v vs
      obtain ⟨hx, hσ, hv, hb⟩ := h1
      exact wp_chain x _ Q b 0 v σ hx (by simpa using hσ) hv (by simpa using hb)
        (by simpa using wp_disp Q σ rest (fun vs' => f (v :: vs')) vs h2 hw)
end TM2RAM


end DNAp1

section DNAp2
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing
def sc : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2
def sd : ℕ → Option Bool
  | 1 => some false
  | 2 => some true
  | _ => none
@[simp] theorem sd_sc : ∀ s, sd (sc s) = s
  | none => rfl
  | some false => rfl
  | some true => rfl
theorem sc_le : ∀ s, sc s ≤ 2
  | none => by simp [sc]
  | some false => by simp [sc]
  | some true => by simp [sc]
section codes
variable {Q : Type} {m : ℕ} (e : Q ≃ Fin m)
def qc : Option Q → ℕ
  | none => 0
  | some q => (e q : ℕ) + 1
def qd : ℕ → Option Q
  | 0 => none
  | v + 1 => if h : v < m then some (e.symm ⟨v, h⟩) else none
@[simp] theorem qd_qc (s : Option Q) : qd e (qc e s) = s := by
  cases s with
  | none => rfl
  | some q => simp [qc, qd]
theorem qc_le (s : Option Q) : qc e s ≤ m := by
  cases s with
  | none => simp [qc]
  | some q => simp only [qc]; have := (e q).isLt; omega
theorem qc_some_pos (q : Q) : 1 ≤ qc e (some q) := by simp [qc]
end codes
def vST : ℕ := 20
def vIP : ℕ := 21
def vN : ℕ := 22
def vIW : ℕ := 23
def vOB : ℕ := 24
def vOC : ℕ := 25
def vINS : ℕ := 29
def vH (i : ℕ) : ℕ := 100 + 2 * i
def vS (i : ℕ) : ℕ := 101 + 2 * i
section step
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q)
def tapeSt (i : ℕ) (wa : Option (Option Bool) × SignType) : St :=
  match wa.1 with
  | none => .asg (vH i) (.add (.v (vH i)) (.c (wa.2 : ℤ)))
  | some s => .seq (.wr (.v (vH i)) (.c (sc s))) (.asg (vH i) (.add (.v (vH i)) (.c (wa.2 : ℤ))))
def inSt : SignType → St
  | .zero => .skip
  | .pos => St.ifLe (.v vIP) (.v vN) (.asg vIP (.add (.v vIP) (.c 1)))
  | .neg => St.ifLe (.c 1) (.v vIP) (.asg vIP (.sub (.v vIP) (.c 1)))
def outSt : Option Bool → St
  | none => .skip
  | some b => .seq (.wr (.add (.v vOB) (.v vOC)) (.c (sc (some b))))
      (.asg vOC (.add (.v vOC) (.c 1)))
def actSt (a : Action k Bool Q) : St :=
  sq ((List.finRange k).map (fun i => tapeSt i.val (a.workTapes i)) ++
    [inSt a.inputTape, outSt a.output, .asg vST (.c (qc e a.state))])
noncomputable def leaf (vals : List ℕ) : St :=
  match qd e (vals.getD 0 0) with
  | none => .skip
  | some q => actSt e (tm.tr q (sd (vals.getD 1 0)) (fun i => sd (vals.getD (i.val + 2) 0)))
def dispList (k m : ℕ) : List (ℕ × ℕ) :=
  (vST, m + 1) :: (vINS, 3) :: (List.finRange k).map (fun i => (vS i.val, 3))
def readSt (k : ℕ) : List St :=
  .asg vINS (.rd (.add (.v vIW) (.v vIP))) ::
    (List.finRange k).map (fun i => .asg (vS i.val) (.rd (.v (vH i.val))))
noncomputable def stepSt : St := sq (readSt k ++ [disp (dispList k m) (leaf e tm)])
theorem dok_stepSt : (stepSt e tm).dok = true := by
  unfold stepSt
  apply dok_sq
  intro s hs
  simp only [List.mem_append, readSt, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hs
  rcases hs with (rfl | ⟨i, _, rfl⟩) | rfl
  · simp [St.dok, Ex.depth]
  · simp [St.dok, Ex.depth]
  · apply dok_disp
    intro vs
    unfold leaf
    split
    · rfl
    · unfold actSt
      apply dok_sq
      intro s hs
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at hs
      rcases hs with ⟨i, _, rfl⟩ | rfl | rfl | rfl
      · unfold tapeSt; split <;> simp [St.dok, Ex.depth]
      · rename_i q _
        generalize (tm.tr q _ _).inputTape = s
        cases s <;> simp [inSt, St.ifLe, St.dok, Ex.depth]
      · generalize (tm.tr _ _ _).output = o
        cases o <;> simp [outSt, St.dok, Ex.depth]
      · simp [St.dok, Ex.depth]
end step
theorem foldr_map_inv {W : ℕ} {α : Type*} (g : α → St) (Inv : List α → (ℕ → ℤ) → Prop)
    (R : (ℕ → ℤ) → Prop) (hstep : ∀ x l σ, Inv (x :: l) σ → wp W (g x) (Inv l) σ)
    (hend : ∀ σ, Inv [] σ → R σ) :
    ∀ l σ, Inv l σ → (l.map g).foldr (fun s Q => wp W s Q) R σ
  | [], σ, h => hend σ h
  | x :: l, σ, h => by
    simp only [List.map_cons, List.foldr_cons]
    exact wp_mono (g x) (fun σ' h' => foldr_map_inv g Inv R hstep hend l σ' h') σ (hstep x l σ h)
def base (Z M i : ℕ) : ℕ := Z + (2 * i + 1) * M
def cellA (Z M i : ℕ) (p : ℤ) : ℕ := ((base Z M i : ℤ) + p).toNat
section rel
variable {k : ℕ} {w : List Bool}
def Oth (k : ℕ) (w : List Bool) (IW Z M st ip : ℕ) (out : List Bool) (σ : ℕ → ℤ) : Prop :=
  σ vST = st ∧ σ vIP = ip ∧ σ vN = w.length ∧ σ vIW = IW ∧ σ vOB = ((Z + 2 * (k * M) : ℕ) : ℤ) ∧
  σ vOC = out.length ∧ σ IW = 0 ∧ σ (IW + w.length + 1) = 0 ∧
  (∀ j (h : j < w.length), σ (IW + 1 + j) = sc (some w[j])) ∧
  (∀ j (h : j < out.length), σ (Z + 2 * (k * M) + j) = sc (some out[j]))
def TapeOK (Z M i : ℕ) (T : ℤ → Option Bool) (P : ℤ) (σ : ℕ → ℤ) : Prop :=
  σ (vH i) = (base Z M i : ℤ) + P ∧
    ∀ p : ℤ, -(M : ℤ) < p → p < M → σ (cellA Z M i p) = sc (T p)
def Tapes (Z M : ℕ) (T : Fin k → ℤ → Option Bool) (P : Fin k → ℤ) (σ : ℕ → ℤ) : Prop :=
  ∀ i : Fin k, TapeOK Z M i.val (T i) (P i) σ
def Lay (k m n IW Z M W : ℕ) : Prop :=
  102 + 2 * k ≤ IW ∧ Z = IW + n + 2 ∧ 2 ≤ M ∧ Z + 2 * (k * M) + 2 * M + m + 8 < 2 ^ W
theorem oth_upd {IW Z M st ip : ℕ} {out : List Bool} {σ : ℕ → ℤ}
    (h : Oth k w IW Z M st ip out σ) (a : ℕ) (v : ℤ) (h1 : 26 ≤ a) (h2 : a ≠ IW)
    (h3 : ∀ j, j ≤ w.length → a ≠ IW + 1 + j)
    (h4 : ∀ j, j < out.length → a ≠ Z + 2 * (k * M) + j) :
    Oth k w IW Z M st ip out (Function.update σ a v) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h
  unfold Oth
  simp only [vST, vIP, vN, vIW, vOB, vOC] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact e1
  · rw [Function.update_of_ne (by omega)]; exact e2
  · rw [Function.update_of_ne (by omega)]; exact e3
  · rw [Function.update_of_ne (by omega)]; exact e4
  · rw [Function.update_of_ne (by omega)]; exact e5
  · rw [Function.update_of_ne (by omega)]; exact e6
  · rw [Function.update_of_ne (Ne.symm h2)]; exact e7
  · rw [Function.update_of_ne (by have := h3 w.length le_rfl; omega)]; exact e8
  · intro j hj; rw [Function.update_of_ne (Ne.symm (h3 j hj.le))]; exact e9 j hj
  · intro j hj; rw [Function.update_of_ne (Ne.symm (h4 j hj))]; exact e10 j hj
theorem tapeOK_upd {Z M i : ℕ} {T : ℤ → Option Bool} {P : ℤ} {σ : ℕ → ℤ}
    (h : TapeOK Z M i T P σ) (a : ℕ) (v : ℤ) (h1 : a ≠ vH i)
    (h2 : ∀ p : ℤ, -(M : ℤ) < p → p < M → a ≠ cellA Z M i p) :
    TapeOK Z M i T P (Function.update σ a v) := by
  refine ⟨by rw [Function.update_of_ne (Ne.symm h1)]; exact h.1, fun p hp1 hp2 => ?_⟩
  rw [Function.update_of_ne (Ne.symm (h2 p hp1 hp2))]; exact h.2 p hp1 hp2
theorem tapes_upd_small {Z M : ℕ} {T : Fin k → ℤ → Option Bool} {P : Fin k → ℤ}
    {σ : ℕ → ℤ} (h : Tapes Z M T P σ) (a : ℕ) (v : ℤ) (ha : a < Z)
    (hH : ∀ i : Fin k, a ≠ vH i.val) : Tapes Z M T P (Function.update σ a v) := by
  intro i
  refine tapeOK_upd (h i) a v (hH i) (fun p hp1 hp2 => ?_)
  unfold cellA base; intro he
  have : (2 * i.val + 1) * M ≥ M := Nat.le_mul_of_pos_left M (by omega)
  omega
theorem insym_code {Q : Type} {IW Z M st : ℕ} {out : List Bool} {σ : ℕ → ℤ}
    (cfg : Cfg k Bool Q w) (h : Oth k w IW Z M st cfg.inputPos out σ) :
    σ (IW + (cfg.inputPos : ℕ)) = sc cfg.inputSymbol := by
  obtain ⟨_, _, _, _, _, _, e7, e8, e9, _⟩ := h
  have hlt := cfg.inputPos.isLt
  by_cases h0 : (cfg.inputPos : ℕ) = 0
  · rw [h0, Nat.add_zero, e7, inputSymbol_eq_none_of_boundary (Or.inl h0)]; rfl
  by_cases h1 : (cfg.inputPos : ℕ) = w.length + 1
  · rw [h1, ← Nat.add_assoc, e8, inputSymbol_eq_none_of_boundary (Or.inr h1)]; rfl
  have hp : (cfg.inputPos : ℕ) - 1 < w.length := by omega
  rw [inputSymbolInner ((cfg.inputPos : ℕ) - 1) (by omega) hp,
    show IW + (cfg.inputPos : ℕ) = IW + 1 + ((cfg.inputPos : ℕ) - 1) by omega, e9 _ hp]
end rel
section steplemma
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q) {w : List Bool}
theorem read_phase {W IW Z M : ℕ} (cfg : Cfg k Bool Q w) (σ : ℕ → ℤ)
    (hL : Lay k m w.length IW Z M W)
    (hO : Oth k w IW Z M (qc e cfg.state) cfg.inputPos cfg.output σ)
    (hT : Tapes Z M cfg.workTapes cfg.workTapePos σ)
    (hB : ∀ i, -(M : ℤ) + 1 < cfg.workTapePos i ∧ cfg.workTapePos i + 1 < M)
    (R : (ℕ → ℤ) → Prop)
    (hcont : ∀ σ', Oth k w IW Z M (qc e cfg.state) cfg.inputPos cfg.output σ' →
      Tapes Z M cfg.workTapes cfg.workTapePos σ' → σ' vINS = sc cfg.inputSymbol →
      (∀ i : Fin k, σ' (vS i.val) = sc (cfg.workTapeSymbols i)) → R σ') :
    (readSt k).foldr (fun s Q => wp W s Q) R σ := by
  obtain ⟨hIW, hZ, hM, hW⟩ := hL
  have hO' := hO
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hO'
  simp only [readSt, List.foldr_cons]
  have hip := cfg.inputPos.isLt
  refine ⟨by simp [vINS], ⟨⟨by simp [Ex.ok, vIW], by simp [Ex.ok, vIP], ?_⟩, ?_⟩, ?_⟩
  · simp only [Ex.eval, e4, e2]; push_cast
    have : ((IW : ℤ) + (cfg.inputPos : ℕ)).natAbs = IW + (cfg.inputPos : ℕ) := by omega
    rw [this]
    have : (2 * k + 2) * M ≥ 0 := Nat.zero_le _
    omega
  · simp only [Ex.eval, e4, e2]; push_cast; omega
  have hval : Ex.eval σ ((Ex.v vIW).add (Ex.v vIP)).rd = sc cfg.inputSymbol := by
    simp only [Ex.eval, e4, e2]
    rw [show ((IW : ℤ) + ((cfg.inputPos : ℕ) : ℤ)).toNat = IW + (cfg.inputPos : ℕ) by omega]
    exact insym_code cfg hO
  rw [hval]
  let Inv : List (Fin k) → (ℕ → ℤ) → Prop := fun l σ' =>
    l.Nodup ∧ Oth k w IW Z M (qc e cfg.state) cfg.inputPos cfg.output σ' ∧
      Tapes Z M cfg.workTapes cfg.workTapePos σ' ∧ σ' vINS = sc cfg.inputSymbol ∧
      ∀ i : Fin k, i ∉ l → σ' (vS i.val) = sc (cfg.workTapeSymbols i)
  refine foldr_map_inv (W := W) _ Inv R ?_ ?_ (List.finRange k) _ ⟨List.nodup_finRange k, ?_, ?_, ?_, ?_⟩
  · rintro x l σ' ⟨hnd, ho, ht, hins, hs⟩
    obtain ⟨hx1, hx2⟩ := ht x
    have hxB := hB x
    have hbase : (base Z M x.val : ℤ) ≥ Z + M := by
      unfold base; push_cast
      have : ((2 * x.val + 1 : ℕ) : ℤ) * M ≥ M := by
        have : (1 : ℤ) ≤ ((2 * x.val + 1 : ℕ) : ℤ) := by push_cast; omega
        nlinarith
      push_cast at this; linarith
    refine ⟨by simp only [vS]; omega, ⟨by simp only [Ex.ok, vH]; omega, ?_⟩, ?_⟩
    · simp only [Ex.eval, hx1]; omega
    simp only [Ex.eval]
    rw [show (σ' (vH x.val)).toNat = cellA Z M x.val (cfg.workTapePos x) by
      rw [hx1]; rfl, hx2 _ (by omega) (by omega)]
    refine ⟨(List.nodup_cons.mp hnd).2, ?_, ?_, ?_, ?_⟩
    · refine oth_upd ho _ _ (by simp only [vS]; omega) (by simp [vS]; omega) (fun j _ => by simp [vS]; omega)
        (fun j _ => by simp [vS]; omega)
    · exact tapes_upd_small ht _ _ (by simp [vS]; omega) (fun i => by simp [vS, vH]; omega)
    · rw [Function.update_of_ne (by simp [vS, vINS]; omega)]; exact hins
    · intro i hi
      by_cases hix : i = x
      · subst hix; rw [Function.update_self]; rfl
      · rw [Function.update_of_ne (by simp [vS]; intro h; exact hix (Fin.ext (by omega)))]
        exact hs i (by simp [hix, hi])
  · rintro σ' ⟨_, ho, ht, hins, hs⟩
    exact hcont σ' ho ht hins (fun i => hs i (by simp))
  · exact oth_upd hO _ _ (by simp [vINS]) (by simp [vINS]; omega) (fun j _ => by simp [vINS]; omega)
      (fun j _ => by simp [vINS]; omega)
  · exact tapes_upd_small hT _ _ (by simp [vINS]; omega) (fun i => by simp [vINS, vH]; omega)
  · simp
  · intro i hi; exact absurd (List.mem_finRange i) hi
end steplemma
theorem base_eq (Z M i : ℕ) : base Z M i = Z + M + 2 * (i * M) := by unfold base; ring
theorem cellA_val {Z M i : ℕ} {p : ℤ} (hp1 : -(M : ℤ) < p) :
    (cellA Z M i p : ℤ) = (base Z M i : ℤ) + p := by
  unfold cellA
  have := base_eq Z M i
  omega
theorem cellA_lo {Z M i : ℕ} {p : ℤ} (hp1 : -(M : ℤ) < p) : Z + 2 * (i * M) < cellA Z M i p := by
  have h := cellA_val (Z := Z) (i := i) hp1
  have := base_eq Z M i
  omega
theorem cellA_hi {Z M i : ℕ} {p : ℤ} (hp1 : -(M : ℤ) < p) (hp2 : p < M) :
    cellA Z M i p < Z + 2 * (i * M) + 2 * M := by
  have h := cellA_val (Z := Z) (i := i) hp1
  have := base_eq Z M i
  omega
theorem mul_step {i j M : ℕ} (h : i < j) : i * M + M ≤ j * M := by
  have := Nat.mul_le_mul_right M (show i + 1 ≤ j by omega)
  rw [Nat.add_mul, one_mul] at this; exact this
theorem cellA_hi' {Z M i k : ℕ} {p : ℤ} (hi : i < k) (hp1 : -(M : ℤ) < p) (hp2 : p < M) :
    cellA Z M i p < Z + 2 * (k * M) := by
  have := cellA_hi (Z := Z) (i := i) hp1 hp2
  have := mul_step (M := M) hi
  omega
theorem cellA_ne {Z M i j : ℕ} {p p' : ℤ} (hp1 : -(M : ℤ) < p) (hp2 : p < M) (hq1 : -(M : ℤ) < p')
    (hq2 : p' < M) (h : i ≠ j ∨ p ≠ p') : cellA Z M i p ≠ cellA Z M j p' := by
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · have h1 := cellA_hi (Z := Z) (i := i) hp1 hp2
    have h2 := cellA_lo (Z := Z) (i := j) hq1
    have := mul_step (M := M) hij
    omega
  · have hp : p ≠ p' := by tauto
    have h1 := cellA_val (Z := Z) (i := i) hp1
    have h2 := cellA_val (Z := Z) (i := i) hq1
    intro he; rw [he] at h1; omega
  · have h1 := cellA_hi (Z := Z) (i := j) hq1 hq2
    have h2 := cellA_lo (Z := Z) (i := i) hp1
    have := mul_step (M := M) hij
    omega
theorem base_bounds {Z M i k : ℕ} (hi : i < k) :
    Z + M ≤ base Z M i ∧ base Z M i + M ≤ Z + 2 * (k * M) := by
  have := base_eq Z M i
  have := mul_step (M := M) hi
  omega
theorem signType_bounds (s : SignType) : -1 ≤ (s : ℤ) ∧ (s : ℤ) ≤ 1 := by
  cases s <;> simp
section actphase
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) {w : List Bool}
theorem tape_step {W IW Z M st ip : ℕ} {out : List Bool} (cfg : Cfg k Bool Q w)
    (a : Action k Bool Q) (hL : Lay k m w.length IW Z M W)
    (hB : ∀ i, -(M : ℤ) + 1 < cfg.workTapePos i ∧ cfg.workTapePos i + 1 < M)
    (hout : out.length < M) (x : Fin k) (l : List (Fin k)) (σ : ℕ → ℤ)
    (hnd : (x :: l).Nodup) (ho : Oth k w IW Z M st ip out σ)
    (hold : ∀ i, i ∈ x :: l → TapeOK Z M i.val (cfg.workTapes i) (cfg.workTapePos i) σ)
    (hnew : ∀ i, i ∉ x :: l →
      TapeOK Z M i.val ((a.apply cfg).workTapes i) ((a.apply cfg).workTapePos i) σ) :
    wp W (tapeSt x.val (a.workTapes x)) (fun σ' => l.Nodup ∧ Oth k w IW Z M st ip out σ' ∧
      (∀ i, i ∈ l → TapeOK Z M i.val (cfg.workTapes i) (cfg.workTapePos i) σ') ∧
      (∀ i, i ∉ l → TapeOK Z M i.val ((a.apply cfg).workTapes i)
        ((a.apply cfg).workTapePos i) σ')) σ := by
  obtain ⟨hIW, hZ, hM, hW⟩ := hL
  obtain ⟨hx1, hx2⟩ := hold x (by simp)
  have hxl : x ∉ l := (List.nodup_cons.mp hnd).1
  have hl : l.Nodup := (List.nodup_cons.mp hnd).2
  obtain ⟨hb1, hb2⟩ := base_bounds (Z := Z) (M := M) x.isLt
  have hpx := hB x
  set P := cfg.workTapePos x with hP
  set mv : ℤ := ((a.workTapes x).2 : ℤ) with hmv
  have hmv1 : -1 ≤ mv ∧ mv ≤ 1 := signType_bounds _
  have hposN : (a.apply cfg).workTapePos x = P + mv := by simp [Action.apply, hP, hmv]
  have hother : ∀ (a' : ℕ) (v : ℤ), (a' = vH x.val ∨ a' = cellA Z M x.val P) →
      ∀ i : Fin k, i ≠ x → ∀ (T : ℤ → Option Bool) (P' : ℤ),
        TapeOK Z M i.val T P' σ → TapeOK Z M i.val T P' (Function.update σ a' v) := by
    intro a' v ha' i hix T P' h
    refine tapeOK_upd h a' v ?_ ?_
    · rcases ha' with rfl | rfl
      · simp only [vH]; intro h'; exact hix (Fin.ext (by omega))
      · have := cellA_lo (Z := Z) (M := M) (i := x.val) (p := P) (by omega)
        (try simp only [vH]); omega
    · intro p hp1 hp2
      rcases ha' with rfl | rfl
      · have := cellA_lo (Z := Z) (M := M) (i := i.val) (p := p) hp1
        (try simp only [vH]); omega
      · exact cellA_ne (by omega) (by omega) hp1 hp2 (Or.inl (fun h' => hix (Fin.ext h'.symm)))
  have hoth : ∀ (a' : ℕ) (v : ℤ), (a' = vH x.val ∨ a' = cellA Z M x.val P) →
      Oth k w IW Z M st ip out (Function.update σ a' v) := by
    intro a' v ha'
    have hc1 := cellA_lo (Z := Z) (M := M) (i := x.val) (p := P) (by omega)
    have hc2 := cellA_hi' (Z := Z) (M := M) (k := k) x.isLt (p := P) (by omega) (by omega)
    rcases ha' with rfl | rfl
    · exact oth_upd ho _ _ (by (try simp only [vH]); omega) (by (try simp only [vH]); omega)
        (fun j _ => by (try simp only [vH]); omega) (fun j _ => by (try simp only [vH]); omega)
    · exact oth_upd ho _ _ (by omega) (by omega) (fun j _ => by omega) (fun j _ => by omega)
  unfold tapeSt
  split
  · 
    rename_i hwr
    have hT : (a.apply cfg).workTapes x = cfg.workTapes x := by simp [Action.apply, hwr]
    simp only [wp, Ex.ok, Ex.eval]
    refine ⟨by (try simp only [vH]); omega, ⟨by (try simp only [vH]); omega, by omega, ?_⟩, ?_⟩
    · rw [hx1]; omega
    refine ⟨hl, hoth _ _ (Or.inl rfl), fun i hi => ?_, fun i hi => ?_⟩
    · exact hother _ _ (Or.inl rfl) i (fun h => hxl (h ▸ hi)) _ _ (hold i (by simp [hi]))
    · by_cases hix : i = x
      · subst hix
        refine ⟨by rw [Function.update_self, hx1, hposN]; ring, fun p hp1 hp2 => ?_⟩
        rw [Function.update_of_ne, hT]
        · exact hx2 p hp1 hp2
        · have := cellA_lo (Z := Z) (M := M) (i := i.val) (p := p) hp1
          (try simp only [vH]); omega
      · exact hother _ _ (Or.inl rfl) i hix _ _ (hnew i (by simp [hix, hi]))
  · 
    rename_i s hwr
    have hT : (a.apply cfg).workTapes x = Function.update (cfg.workTapes x) P s := by
      simp [Action.apply, hwr, hP]
    simp only [wp, Ex.ok, Ex.eval]
    have hcx : (σ (vH x.val)).toNat = cellA Z M x.val P := by rw [hx1]; rfl
    refine ⟨by (try simp only [vH]); omega, by have := sc_le s; simp; omega,
      by rw [hx1]; omega, ?_⟩
    rw [hcx]
    have hvh : Function.update σ (cellA Z M x.val P) (sc s : ℤ) (vH x.val) = σ (vH x.val) := by
      rw [Function.update_of_ne]
      have := cellA_lo (Z := Z) (M := M) (i := x.val) (p := P) (by omega)
      (try simp only [vH]); omega
    refine ⟨by (try simp only [vH]); omega, ⟨by (try simp only [vH]); omega, by omega, ?_⟩, ?_⟩
    · rw [hvh, hx1]; omega
    rw [hvh]
    set σ1 := Function.update σ (cellA Z M x.val P) (sc s : ℤ) with hσ1
    have hoth1 := hoth _ (sc s : ℤ) (Or.inr rfl)
    have hother1 := hother _ (sc s : ℤ) (Or.inr rfl)
    refine ⟨hl, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · refine oth_upd hoth1 _ _ (by (try simp only [vH]); omega) (by (try simp only [vH]); omega)
        (fun j _ => by (try simp only [vH]); omega) (fun j _ => by (try simp only [vH]); omega)
    · have hix : i ≠ x := fun h => hxl (h ▸ hi)
      refine tapeOK_upd (hother1 i hix _ _ (hold i (by simp [hi]))) _ _ ?_ ?_
      · simp only [vH]; intro h'; exact hix (Fin.ext (by omega))
      · intro p hp1 hp2
        have := cellA_lo (Z := Z) (M := M) (i := i.val) (p := p) hp1
        (try simp only [vH]); omega
    · by_cases hix : i = x
      · subst hix
        refine ⟨by rw [Function.update_self, hx1, hposN]; ring, fun p hp1 hp2 => ?_⟩
        rw [Function.update_of_ne (by
          have := cellA_lo (Z := Z) (M := M) (i := i.val) (p := p) hp1
          (try simp only [vH]); omega), hT, hσ1]
        by_cases hpP : p = P
        · subst hpP; simp
        · rw [Function.update_of_ne (cellA_ne hp1 hp2 (by omega) (by omega) (Or.inr hpP)),
            Function.update_of_ne hpP]
          exact hx2 p hp1 hp2
      · refine tapeOK_upd (hother1 i hix _ _ (hnew i (by simp [hix, hi]))) _ _ ?_ ?_
        · simp only [vH]; intro h'; exact hix (Fin.ext (by omega))
        · intro p hp1 hp2
          have := cellA_lo (Z := Z) (M := M) (i := i.val) (p := p) hp1
          (try simp only [vH]); omega
theorem oth_set_st {IW Z M st ip : ℕ} {out : List Bool} {σ : ℕ → ℤ}
    (h : Oth k w IW Z M st ip out σ) (hIW : 102 ≤ IW) (hZ : 102 ≤ Z) (st' : ℕ) :
    Oth k w IW Z M st' ip out (Function.update σ vST st') := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h
  unfold Oth; simp only [vST, vIP, vN, vIW, vOB, vOC] at *
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩ <;>
    (try rw [Function.update_of_ne (by omega)]) <;> first | assumption | exact e9 j hj | exact e10 j hj
theorem oth_set_ip {IW Z M st ip : ℕ} {out : List Bool} {σ : ℕ → ℤ}
    (h : Oth k w IW Z M st ip out σ) (hIW : 102 ≤ IW) (hZ : 102 ≤ Z) (ip' : ℕ) :
    Oth k w IW Z M st ip' out (Function.update σ vIP ip') := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h
  unfold Oth; simp only [vST, vIP, vN, vIW, vOB, vOC] at *
  refine ⟨?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩ <;>
    (try rw [Function.update_of_ne (by omega)]) <;> first | assumption | exact e9 j hj | exact e10 j hj
theorem in_step {W IW Z M st : ℕ} {out : List Bool} {T : Fin k → ℤ → Option Bool} {P : Fin k → ℤ}
    {σ : ℕ → ℤ} (cfg : Cfg k Bool Q w) (s : SignType) (hL : Lay k m w.length IW Z M W)
    (hO : Oth k w IW Z M st cfg.inputPos out σ) (hT : Tapes Z M T P σ) (R : (ℕ → ℤ) → Prop)
    (hR : ∀ σ', Oth k w IW Z M st (moveInputPos cfg.inputPos s) out σ' → Tapes Z M T P σ' → R σ') :
    wp W (inSt s) R σ := by
  obtain ⟨hIW, hZ, hM, hW⟩ := hL
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hip := cfg.inputPos.isLt
  have hv := val_moveInputPos_eq cfg.inputPos s
  have e2 := hO.2.1
  have e3 := hO.2.2.1
  have hTup : ∀ v : ℤ, Tapes Z M T P (Function.update σ vIP v) := fun v =>
    tapes_upd_small hT _ _ (by simp only [vIP]; omega) (fun i => by simp only [vIP, vH]; omega)
  cases s with
  | zero =>
    simp only [inSt, wp]
    exact hR σ (by simpa using hO) hT
  | pos =>
    simp only [inSt, St.ifLe, wp, Ex.ok, Ex.eval, e2, e3]
    simp only [SignType.pos_eq_one, SignType.coe_one] at hv
    refine ⟨by simp only [vIP]; omega, by simp only [vN]; omega, fun hle => ?_, fun hle => ?_⟩
    · refine ⟨by simp only [vIP]; omega, ⟨by simp only [vIP]; omega, by simp; omega, by have := hW0; omega⟩, ?_⟩
      have : (moveInputPos cfg.inputPos 1 : ℕ) = (cfg.inputPos : ℕ) + 1 := by omega
      refine hR _ ?_ (by simpa using hTup _)
      rw [show ((cfg.inputPos : ℕ) : ℤ) + 1 = ((moveInputPos cfg.inputPos 1 : ℕ) : ℤ) by omega]
      exact oth_set_ip hO (by omega) (by omega) _
    · have : (moveInputPos cfg.inputPos 1 : ℕ) = (cfg.inputPos : ℕ) := by omega
      refine hR σ ?_ hT
      rw [SignType.pos_eq_one, this]; exact hO
  | neg =>
    simp only [inSt, St.ifLe, wp, Ex.ok, Ex.eval, e2, e3]
    simp only [SignType.neg_eq_neg_one, SignType.coe_neg, SignType.coe_one] at hv
    refine ⟨by simpa using hW0, by simp only [vIP]; omega, fun hle => ?_, fun hle => ?_⟩
    · refine ⟨by simp only [vIP]; omega, ⟨by simp only [vIP]; omega, by simp; omega, by have := hW0; omega⟩, ?_⟩
      have : (moveInputPos cfg.inputPos (-1) : ℕ) = (cfg.inputPos : ℕ) - 1 := by omega
      refine hR _ ?_ (by simpa using hTup _)
      rw [show ((cfg.inputPos : ℕ) : ℤ) - 1 = ((moveInputPos cfg.inputPos (-1) : ℕ) : ℤ) by omega]
      rw [SignType.neg_eq_neg_one]
      exact oth_set_ip hO (by omega) (by omega) _
    · have : (moveInputPos cfg.inputPos (-1) : ℕ) = (cfg.inputPos : ℕ) := by omega
      refine hR σ ?_ hT
      rw [SignType.neg_eq_neg_one, this]; exact hO
theorem out_step {W IW Z M st ip : ℕ} {out : List Bool} {T : Fin k → ℤ → Option Bool}
    {P : Fin k → ℤ} {σ : ℕ → ℤ} (o : Option Bool) (hL : Lay k m w.length IW Z M W)
    (hO : Oth k w IW Z M st ip out σ) (hT : Tapes Z M T P σ) (hout : out.length + 1 < M)
    (R : (ℕ → ℤ) → Prop)
    (hR : ∀ σ', Oth k w IW Z M st ip (out ++ o.toList) σ' → Tapes Z M T P σ' → R σ') :
    wp W (outSt o) R σ := by
  obtain ⟨hIW, hZ, hM, hW⟩ := hL
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  cases o with
  | none => simpa [outSt, wp] using hR σ (by simpa using hO) hT
  | some b =>
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hO
    simp only [outSt, wp, Ex.ok, Ex.eval, e5, e6]
    have hsc := sc_le (some b)
    refine ⟨⟨by simp only [vOB]; omega, by simp only [vOC]; omega, by push_cast; omega⟩,
      by simp; omega, by push_cast; omega, ?_⟩
    rw [show (((Z + 2 * (k * M) : ℕ) : ℤ) + (out.length : ℤ)).toNat = Z + 2 * (k * M) + out.length
      by omega]
    set A := Z + 2 * (k * M) + out.length with hA
    have hlo : 26 ≤ A := by omega
    simp only [Function.update_of_ne (show vOC ≠ A by simp only [vOC]; omega), e6]
    refine ⟨by simp only [vOC]; omega, ⟨by simp only [vOC]; omega, by simp; omega, by omega⟩, ?_⟩
    apply hR
    · unfold Oth; simp only [vST, vIP, vN, vIW, vOB, vOC, Option.toList_some] at *
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e1
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e2
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e3
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e4
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e5
      · simp
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e7
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e8
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e9 j hj
      · rw [Function.update_of_ne (by omega)]
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hjl : j < out.length
        · rw [Function.update_of_ne (by omega), e10 j hjl, List.getElem_append_left hjl]
        · have hj' : j = out.length := by omega
          subst hj'
          rw [← hA, Function.update_self]; simp
    · refine tapes_upd_small ?_ _ _ (by simp only [vOC]; omega) (fun i => by simp only [vOC, vH]; omega)
      intro i
      refine tapeOK_upd (hT i) _ _ (by simp only [vH]; omega) (fun p hp1 hp2 => ?_)
      have := cellA_hi' (Z := Z) (M := M) (k := k) i.isLt hp1 hp2
      omega
theorem act_phase {W IW Z M st : ℕ} (cfg : Cfg k Bool Q w) (a : Action k Bool Q) (σ : ℕ → ℤ)
    (hL : Lay k m w.length IW Z M W)
    (hO : Oth k w IW Z M st cfg.inputPos cfg.output σ)
    (hT : Tapes Z M cfg.workTapes cfg.workTapePos σ)
    (hB : ∀ i, -(M : ℤ) + 1 < cfg.workTapePos i ∧ cfg.workTapePos i + 1 < M)
    (hout : cfg.output.length + 1 < M) :
    wp W (actSt e a) (fun σ' => Oth k w IW Z M (qc e (a.apply cfg).state) (a.apply cfg).inputPos
      (a.apply cfg).output σ' ∧ Tapes Z M (a.apply cfg).workTapes (a.apply cfg).workTapePos σ') σ := by
  have hL' := hL
  obtain ⟨hIW, hZ, hM, hW⟩ := hL'
  unfold actSt
  rw [wp_sq, List.foldr_append]
  refine foldr_map_inv (W := W) (fun i : Fin k => tapeSt i.val (a.workTapes i))
    (fun l σ' => l.Nodup ∧ Oth k w IW Z M st cfg.inputPos cfg.output σ' ∧
      (∀ i, i ∈ l → TapeOK Z M i.val (cfg.workTapes i) (cfg.workTapePos i) σ') ∧
      (∀ i, i ∉ l → TapeOK Z M i.val ((a.apply cfg).workTapes i) ((a.apply cfg).workTapePos i) σ'))
    _ ?_ ?_ (List.finRange k) σ ⟨List.nodup_finRange k, hO, fun i _ => hT i,
      fun i hi => absurd (List.mem_finRange i) hi⟩
  · rintro x l σ' ⟨hnd, ho, hold, hnew⟩
    exact tape_step cfg a hL hB (by omega) x l σ' hnd ho hold hnew
  · rintro σ' ⟨_, ho, _, hnew⟩
    have ht : Tapes Z M (a.apply cfg).workTapes (a.apply cfg).workTapePos σ' :=
      fun i => hnew i (by simp)
    simp only [List.foldr_cons, List.foldr_nil]
    refine in_step cfg a.inputTape hL ho ht _ (fun σ2 ho2 ht2 => ?_)
    refine out_step a.output hL ho2 ht2 hout _ (fun σ3 ho3 ht3 => ?_)
    have hq := qc_le e a.state
    simp only [wp, Ex.ok, Ex.eval]
    refine ⟨by simp only [vST]; omega, by simp; omega, ?_, ?_⟩
    · have := oth_set_st ho3 (by omega) (by omega) (qc e a.state)
      simpa [Action.apply] using this
    · exact tapes_upd_small ht3 _ _ (by simp only [vST]; omega) (fun i => by simp only [vST, vH]; omega)
end actphase
section steplemma2
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q) {w : List Bool}
theorem step_wp {W IW Z M : ℕ} (cfg : Cfg k Bool Q w) (q : Q) (hq : cfg.state = some q)
    (σ : ℕ → ℤ) (hL : Lay k m w.length IW Z M W)
    (hO : Oth k w IW Z M (qc e cfg.state) cfg.inputPos cfg.output σ)
    (hT : Tapes Z M cfg.workTapes cfg.workTapePos σ)
    (hB : ∀ i, -(M : ℤ) + 1 < cfg.workTapePos i ∧ cfg.workTapePos i + 1 < M)
    (hout : cfg.output.length + 1 < M) :
    wp W (stepSt e tm) (fun σ' => Oth k w IW Z M (qc e (tm.step cfg).state) (tm.step cfg).inputPos
      (tm.step cfg).output σ' ∧ Tapes Z M (tm.step cfg).workTapes (tm.step cfg).workTapePos σ') σ := by
  have hL' := hL
  obtain ⟨hIW, hZ, hM, hW⟩ := hL'
  rw [MultiTapeTM.step_of_state hq]
  unfold stepSt
  rw [wp_sq, List.foldr_append]
  refine read_phase e cfg σ hL hO hT hB _ (fun σ' ho ht hins hs => ?_)
  simp only [List.foldr_cons, List.foldr_nil]
  have hqm := qc_le e (some q)
  refine wp_disp _ σ' (dispList k m) (leaf e tm)
    (qc e (some q) :: sc cfg.inputSymbol :: (List.finRange k).map (fun i => sc (cfg.workTapeSymbols i)))
    ?_ ?_
  · refine List.Forall₂.cons ⟨by simp [vST], by rw [ho.1, hq], by omega, by omega⟩
      (List.Forall₂.cons ⟨by simp [vINS], hins, by have := sc_le cfg.inputSymbol; omega, by omega⟩ ?_)
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro i _
    exact ⟨by simp only [vS]; omega, hs i, by have := sc_le (cfg.workTapeSymbols i); omega, by omega⟩
  · have key : ∀ i : Fin k, ((List.finRange k).map
        (fun i => sc (cfg.workTapeSymbols i))).getD i.val 0 = sc (cfg.workTapeSymbols i) := by
      intro i; simp [List.getD_eq_getElem?_getD]
    unfold leaf
    simp only [List.getD_cons_zero, List.getD_cons_succ, qd_qc, key, sd_sc]
    exact act_phase e cfg _ σ' hL ho ht hB hout
end steplemma2
end TM2RAM


end DNAp2

section DNAp3
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing
section tmfacts
variable {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q) (w : List Bool)
theorem halted_of_runsInTime {t : ℕ} (h : tm.RunsInTime w t) :
    (tm.runFrom (tm.initCfg w) t).state = none := by
  have := h (MultiTapeNTM.ComputationPath.ofDeterministic tm w t) le_rfl
  rwa [MultiTapeTM.computationPath_last_eq_runFrom] at this
theorem runFrom_succ' (cfg : Cfg k Bool Q w) (u : ℕ) :
    tm.runFrom cfg (u + 1) = tm.step (tm.runFrom cfg u) :=
  Function.iterate_succ_apply' _ _ _
theorem runFrom_bounds (u : ℕ) :
    (∀ i, -(u : ℤ) ≤ (tm.runFrom (tm.initCfg w) u).workTapePos i ∧
      (tm.runFrom (tm.initCfg w) u).workTapePos i ≤ u) ∧
    (tm.runFrom (tm.initCfg w) u).output.length ≤ u := by
  induction u with
  | zero => simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg]
  | succ u ih =>
    rw [runFrom_succ']
    rcases hq : (tm.runFrom (tm.initCfg w) u).state with _ | q
    · rw [MultiTapeTM.step_of_halt hq]
      refine ⟨fun i => ?_, by have := ih.2; omega⟩
      have := ih.1 i; push_cast; omega
    · rw [MultiTapeTM.step_of_state hq]
      refine ⟨fun i => ?_, ?_⟩
      · have := ih.1 i
        have := signType_bounds ((tm.tr q (tm.runFrom (tm.initCfg w) u).inputSymbol
          (tm.runFrom (tm.initCfg w) u).workTapeSymbols).workTapes i).2
        simp only [Action.apply]; push_cast; omega
      · have := ih.2
        simp only [Action.apply, List.length_append]
        generalize (tm.tr _ _ _).output = o
        cases o <;> simp only [Option.toList_none, Option.toList_some, List.length_nil,
          List.length_singleton] <;> omega
end tmfacts
section mainloop
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q) (w : List Bool)
def LInv (IW Z M u0 : ℕ) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  j ≤ u0 ∧ Oth k w IW Z M (qc e (tm.runFrom (tm.initCfg w) (u0 - j)).state)
    (tm.runFrom (tm.initCfg w) (u0 - j)).inputPos (tm.runFrom (tm.initCfg w) (u0 - j)).output σ ∧
    Tapes Z M (tm.runFrom (tm.initCfg w) (u0 - j)).workTapes
      (tm.runFrom (tm.initCfg w) (u0 - j)).workTapePos σ
noncomputable def mainLoop : St := .loop (.c 1) (.v vST) (stepSt e tm)
theorem mainLoop_sht {W IW Z M : ℕ} (u0 : ℕ) (hu0 : (tm.runFrom (tm.initCfg w) u0).state = none)
    (hlive : ∀ u < u0, (tm.runFrom (tm.initCfg w) u).state ≠ none)
    (hL : Lay k m w.length IW Z M W) (hM : u0 + 2 ≤ M) :
    SHT W (mainLoop e tm) (LInv e tm w IW Z M u0 u0) (LInv e tm w IW Z M u0 0)
      (1 + 1 + (u0 * ((stepSt e tm).cost + (1 + 1) + 2) + 2)) := by
  have hL' := hL
  obtain ⟨hIW, hZ, hM2, hW⟩ := hL'
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have := SHT.loop (W := W) (a := .c 1) (b := .v vST) (s := stepSt e tm) (LInv e tm w IW Z M u0)
    (Tb := (stepSt e tm).cost) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun j σ _ => ⟨by simp only [Ex.ok]; simpa using hW0, by simp [Ex.ok, vST]⟩)
    (fun σ h => by
      obtain ⟨_, ho, _⟩ := h
      simp only [Ex.eval, ho.1, Nat.sub_zero, hu0, qc]; simp)
    (fun j σ h => by
      obtain ⟨hj, ho, _⟩ := h
      simp only [Ex.eval, ho.1]
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hlive (u0 - (j + 1)) (by omega))
      rw [hq]; exact_mod_cast qc_some_pos e q)
    (fun j => SHT.of_wp (dok_stepSt e tm) (fun σ h => by
      obtain ⟨hj, ho, ht⟩ := h
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hlive (u0 - (j + 1)) (by omega))
      have hb := runFrom_bounds tm w (u0 - (j + 1))
      have hs := step_wp e tm _ q hq σ hL ho ht
        (fun i => by have := hb.1 i; omega) (by have := hb.2; omega)
      refine wp_mono _ (fun σ' h' => ?_) σ hs
      refine ⟨by omega, ?_⟩
      rw [show u0 - j = u0 - (j + 1) + 1 by omega, runFrom_succ']
      exact h') le_rfl) u0
  unfold mainLoop; simpa only [Ex.size] using this
end mainloop
def vPW : ℕ := 30
def vM : ℕ := 31
def vZ : ℕ := 32
def powSt : St := .asg vPW (.mul (.v vPW) (.add (.v vN) (.c 1)))
def initSt (k c d q0 : ℕ) : St :=
  sq ([.asg vPW (.c 1)] ++ List.replicate d powSt ++
    [.asg vM (.add (.mul (.c (c : ℤ)) (.v vPW)) (.c 2)),
     .asg vZ (.add (.add (.v vIW) (.v vN)) (.c 2)),
     .asg vOB (.add (.v vZ) (.mul (.c ((2 * k : ℕ) : ℤ)) (.v vM))),
     .asg vST (.c (q0 : ℤ)), .asg vIP (.c 1), .asg vOC (.c 0)] ++
    (List.finRange k).map (fun i => .asg (vH i.val) (.add (.v vZ) (.mul (.c ((2 * i.val + 1 : ℕ) : ℤ)) (.v vM)))))
theorem dok_initSt (k c d q0 : ℕ) : (initSt k c d q0).dok = true := by
  unfold initSt
  apply dok_sq
  intro s hs
  simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.mem_map, List.not_mem_nil,
    or_false] at hs
  rcases hs with ((rfl | ⟨_, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl)) | ⟨i, _, rfl⟩ <;>
    simp [St.dok, Ex.depth, powSt]
theorem pow_phase {W n : ℕ} (R : (ℕ → ℤ) → Prop) :
    ∀ (j i : ℕ) (σ : ℕ → ℤ), σ vPW = (((n + 1) ^ i : ℕ) : ℤ) → σ vN = (n : ℤ) → (n + 1) ^ (i + j) < 2 ^ W →
      (∀ σ', σ' vPW = (((n + 1) ^ (i + j) : ℕ) : ℤ) → (∀ a, a ≠ vPW → σ' a = σ a) → R σ') →
      (List.replicate j powSt).foldr (fun s Q => wp W s Q) R σ
  | 0, i, σ, _, _, _, hR => hR σ (by simpa) (fun _ _ => rfl)
  | j + 1, i, σ, h1, h2, hW, hR => by
    have hp : (n + 1) ^ i * (n + 1) ≤ (n + 1) ^ (i + (j + 1)) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hn : n + 1 ≤ (n + 1) ^ (i + (j + 1)) := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [List.replicate_succ, List.foldr_cons, powSt, wp, Ex.ok, Ex.eval, h1, h2]
    refine ⟨by simp [vPW], ⟨by simp [vPW], ⟨by simp [vN], by simp only [Int.natAbs_one]; omega,
      by rw [show ((n : ℤ) + 1).natAbs = n + 1 by omega]; omega⟩,
      by rw [show ((((n + 1) ^ i : ℕ) : ℤ) * ((n : ℤ) + 1)) = (((n + 1) ^ i * (n + 1) : ℕ) : ℤ)
        by push_cast; ring, Int.natAbs_natCast]; omega⟩, ?_⟩
    refine pow_phase R j (i + 1) _ (by
        rw [Function.update_self]; push_cast; ring)
      (by rw [Function.update_of_ne (by simp [vN, vPW])]; exact h2)
      (by rwa [show i + 1 + j = i + (j + 1) by omega]) (fun σ' h1' h2' => hR σ'
        (by rw [h1', show i + 1 + j = i + (j + 1) by omega])
        (fun a ha => by rw [h2' a ha, Function.update_of_ne ha]))
def InitPost (k c d q0 : ℕ) (σ0 σ : ℕ → ℤ) : Prop :=
  let n := (σ0 vN).toNat
  let M := c * (n + 1) ^ d + 2
  let Z := (σ0 vIW).toNat + n + 2
  σ vM = M ∧ σ vZ = Z ∧ σ vOB = ((Z + 2 * (k * M) : ℕ) : ℤ) ∧ σ vST = q0 ∧ σ vIP = 1 ∧ σ vOC = 0 ∧
    (∀ i : Fin k, σ (vH i.val) = base Z M i.val) ∧ σ vN = σ0 vN ∧ σ vIW = σ0 vIW ∧
    ∀ a, 102 + 2 * k ≤ a → σ a = σ0 a
theorem initSt_sht {W : ℕ} (k c d q0 n IW : ℕ) (R : (ℕ → ℤ) → Prop) (hq : q0 < 2 ^ W)
    (hW : IW + n + 2 + (2 * k + 2) * (c * (n + 1) ^ d + 2) + (n + 1) ^ d + c + 8 < 2 ^ W) :
    SHT W (initSt k c d q0) (fun σ => σ vN = (n : ℤ) ∧ σ vIW = (IW : ℤ) ∧ R σ)
      (fun σ => ∃ σ0, σ0 vN = (n : ℤ) ∧ σ0 vIW = (IW : ℤ) ∧ R σ0 ∧ InitPost k c d q0 σ0 σ)
      (initSt k c d q0).cost := by
  apply SHT.of_wp (dok_initSt k c d q0) _ le_rfl
  rintro σ0 ⟨hn, hiw, hR⟩
  set P := (n + 1) ^ d with hP
  set M := c * P + 2 with hMdef
  set Z := IW + n + 2 with hZdef
  have hc : c ≤ c * P := Nat.le_mul_of_pos_right c (Nat.pow_pos (by omega))
  have hk2 : (2 * k + 2) * M = 2 * (k * M) + 2 * M := by ring
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  unfold initSt
  simp only [wp_sq, List.foldr_append, List.foldr_cons, List.foldr_nil]
  refine ⟨by simp [vPW], by simp [Ex.ok]; omega, ?_⟩
  refine pow_phase _ d 0 _ (by simp [Ex.eval]) (by rw [Function.update_of_ne (by simp [vN, vPW])]; exact hn)
    (by simp only [Nat.zero_add]; omega) (fun σ1 h1 h2 => ?_)
  simp only [Nat.zero_add] at h1
  replace h1 : σ1 vPW = (P : ℤ) := h1
  have h1N : σ1 vN = n := by rw [h2 _ (by simp [vN, vPW]), Function.update_of_ne (by simp [vN, vPW])]; exact hn
  have h1W : σ1 vIW = IW := by rw [h2 _ (by simp [vIW, vPW]), Function.update_of_ne (by simp [vIW, vPW])]; exact hiw
  have h1F : ∀ a, 102 + 2 * k ≤ a → σ1 a = σ0 a := fun a ha => by
    rw [h2 _ (by simp [vPW]; omega), Function.update_of_ne (by simp [vPW]; omega)]
  have hMz : (c : ℤ) * (P : ℤ) + 2 = (M : ℤ) := by simp [hMdef]
  have hZz : (IW : ℤ) + (n : ℤ) + 2 = (Z : ℤ) := by simp [hZdef]
  have hkMz : (((2 * k : ℕ) : ℤ)) * (M : ℤ) = ((2 * (k * M) : ℕ) : ℤ) := by push_cast; ring
  have hcP : (c : ℤ) * (P : ℤ) = ((c * P : ℕ) : ℤ) := by push_cast; ring
  simp only [wp, Ex.ok, Ex.eval, Function.update_self,
    Function.update_of_ne (show vPW ≠ vM by simp [vPW, vM]),
    Function.update_of_ne (show vIW ≠ vM by simp [vIW, vM]),
    Function.update_of_ne (show vN ≠ vM by simp [vN, vM]),
    Function.update_of_ne (show vIW ≠ vZ by simp [vIW, vZ]),
    Function.update_of_ne (show vN ≠ vZ by simp [vN, vZ]),
    Function.update_of_ne (show vM ≠ vZ by simp [vZ, vM]),
    Function.update_of_ne (show vZ ≠ vOB by simp [vZ, vOB]),
    Function.update_of_ne (show vM ≠ vOB by simp [vOB, vM]), h1, h1N, h1W, hMz, hZz, hkMz]
  have hkM : k ≤ k * M := Nat.le_mul_of_pos_right k (by omega)
  constructorm* _ ∧ _
  all_goals first
    | omega
    | (simp only [hcP, Int.natAbs_natCast]; omega)
    | (simp only [vM, vPW, vZ, vIW, vN, vOB, vST, vIP, vOC]; omega)
    | (simp only [Int.natAbs_natCast]; omega)
    | (simp; omega)
    | skip
  set σ2 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update σ1 vM (M : ℤ)) vZ (Z : ℤ)) vOB ((Z : ℤ) + ((2 * (k * M) : ℕ) : ℤ))) vST (q0 : ℤ))
    vIP 1) vOC 0 with hσ2
  have hsmall : ∀ a, 102 + 2 * k ≤ a → σ2 a = σ0 a := by
    intro a ha; rw [hσ2]
    simp only [Function.update_of_ne (show a ≠ vOC by simp [vOC]; omega),
      Function.update_of_ne (show a ≠ vIP by simp [vIP]; omega),
      Function.update_of_ne (show a ≠ vST by simp [vST]; omega),
      Function.update_of_ne (show a ≠ vOB by simp [vOB]; omega),
      Function.update_of_ne (show a ≠ vZ by simp [vZ]; omega),
      Function.update_of_ne (show a ≠ vM by simp [vM]; omega)]
    exact h1F a ha
  let Facts : (ℕ → ℤ) → Prop := fun σ => σ vM = M ∧ σ vZ = Z ∧
    σ vOB = ((Z + 2 * (k * M) : ℕ) : ℤ) ∧ σ vST = q0 ∧ σ vIP = 1 ∧ σ vOC = 0 ∧ σ vN = n ∧
    σ vIW = IW ∧ ∀ a, 102 + 2 * k ≤ a → σ a = σ0 a
  have hF2 : Facts σ2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsmall⟩ <;> rw [hσ2] <;>
      simp [Function.update_apply, vM, vZ, vOB, vST, vIP, vOC, vN, vIW] <;>
      first | exact h1N | exact h1W
  have hupd : ∀ (i : Fin k) (σ : ℕ → ℤ) (v : ℤ), Facts σ → Facts (Function.update σ (vH i.val) v) := by
    intro i σ v ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
    all_goals first
      | (rw [Function.update_of_ne (by simp only [vH, vM, vZ, vOB, vST, vIP, vOC, vN, vIW]; omega)]; assumption)
      | (rw [Function.update_of_ne (by simp only [vH]; omega)]; exact f9 a ha)
  refine foldr_map_inv (W := W) _ (fun l σ => l.Nodup ∧ Facts σ ∧
      ∀ i : Fin k, i ∉ l → σ (vH i.val) = base Z M i.val) _ ?_ ?_ (List.finRange k) σ2
    ⟨List.nodup_finRange k, hF2, fun i hi => absurd (List.mem_finRange i) hi⟩
  · rintro x l σ ⟨hnd, hF, hH⟩
    obtain ⟨f1, f2, _⟩ := hF
    have hb := base_bounds (Z := Z) (M := M) x.isLt
    have hbe := base_eq Z M x.val
    have hxM : (((2 * x.val + 1 : ℕ) : ℤ)) * (M : ℤ) = (((2 * x.val + 1) * M : ℕ) : ℤ) := by
      push_cast; ring
    have hxM2 : (2 * x.val + 1) * M = M + 2 * (x.val * M) := by ring
    have hxk : 2 * x.val + 1 ≤ (2 * x.val + 1) * M := Nat.le_mul_of_pos_right _ (by omega)
    simp only [wp, Ex.ok, Ex.eval, f1, f2, hxM]
    refine ⟨by simp only [vH]; omega, ⟨by simp [vZ], ⟨by simp; omega, by simp [vM],
      by rw [Int.natAbs_natCast]; omega⟩, by rw [← Nat.cast_add, Int.natAbs_natCast]; omega⟩,
      (List.nodup_cons.mp hnd).2,
      hupd x σ _ ⟨f1, f2, by tauto⟩, fun i hi => ?_⟩
    by_cases hix : i = x
    · subst hix; rw [Function.update_self]; unfold base; push_cast; ring
    · rw [Function.update_of_ne (by simp only [vH]; intro h; exact hix (Fin.ext (by omega)))]
      exact hH i (by simp [hix, hi])
  · rintro σ ⟨_, ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩, hH⟩
    refine ⟨σ0, hn, hiw, hR, ?_⟩
    have hn' : (σ0 vN).toNat = n := by rw [hn]; simp
    have hiw' : (σ0 vIW).toNat = IW := by rw [hiw]; simp
    simp only [InitPost, hn', hiw']
    exact ⟨f1, f2, f3, f4, f5, f6, fun i => hH i (by simp), by rw [f7, hn], by rw [f8, hiw], f9⟩
end TM2RAM


end DNAp3

section DNAp4
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def bval : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * bval l
theorem bval_append_single : ∀ (l : List Bool) (b : Bool),
    bval (l ++ [b]) = bval l + (if b then 2 ^ l.length else 0)
  | [], b => by cases b <;> simp [bval]
  | c :: l, b => by
    simp only [List.cons_append, bval, bval_append_single l b, List.length_cons, pow_succ]
    cases b <;> simp <;> ring
theorem bval_lt : ∀ l : List Bool, bval l < 2 ^ l.length
  | [] => by simp [bval]
  | b :: l => by
    have := bval_lt l
    simp only [bval, List.length_cons, pow_succ]
    split <;> omega
theorem bits_pos (n : ℕ) (h : 0 < n) : n.bits = decide (n % 2 = 1) :: (n / 2).bits := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [Nat.bit0_bits m (by omega)]; congr 1
    · simp
    · congr 1; omega
  · rw [Nat.bit1_bits]; congr 1
    · simp [Nat.add_mod]
    · congr 1; omega
theorem bval_bits (n : ℕ) : bval n.bits = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [bval]
    · rw [bits_pos n hn, bval, ih (n / 2) (by omega)]
      by_cases h : n % 2 = 1 <;> simp [h] <;> omega
def WordAt (σ : ℕ → ℤ) (A : ℕ) (u : List Bool) : Prop :=
  ∀ j (h : j < u.length), σ (A + j) = sc (some u[j])
theorem wordAt_append {σ : ℕ → ℤ} {A : ℕ} {u v : List Bool} :
    WordAt σ A (u ++ v) ↔ WordAt σ A u ∧ WordAt σ (A + u.length) v := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h j (by simp; omega); rwa [List.getElem_append_left hj] at this
    · have := h (u.length + j) (by simp; omega)
      rw [← Nat.add_assoc] at this
      rw [this]; congr 2; simp [List.getElem_append_right]
  · rintro ⟨h1, h2⟩ j hj
    by_cases hj' : j < u.length
    · rw [List.getElem_append_left hj']; exact h1 j hj'
    · have := h2 (j - u.length) (by simp at hj; omega)
      rw [show A + u.length + (j - u.length) = A + j by omega] at this
      rw [this]; congr 2; rw [List.getElem_append_right (by omega)]
theorem wordAt_cons {σ : ℕ → ℤ} {A : ℕ} {b : Bool} {u : List Bool} :
    WordAt σ A (b :: u) ↔ σ A = sc (some b) ∧ WordAt σ (A + 1) u := by
  rw [show b :: u = [b] ++ u from rfl, wordAt_append]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by simpa using h1 0 (by simp), by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun j hj => by simp at hj; subst hj; simpa using h1, by simpa using h2⟩
theorem wordAt_upd {σ : ℕ → ℤ} {A : ℕ} {u : List Bool} (h : WordAt σ A u) (a : ℕ) (v : ℤ)
    (ha : a < A ∨ A + u.length ≤ a) : WordAt (Function.update σ a v) A u := by
  intro j hj
  rw [Function.update_of_ne (by omega)]; exact h j hj
theorem length_frame (u : List Bool) : (frame u).length = 2 * u.length + 1 := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [frame_cons]; simp [ih]; ring
theorem length_encList_cons (z : ℤ) (l : List ℤ) :
    (encList encIntBin (z :: l)).length = (encList encIntBin l).length + 2 * z.natAbs.size + 3 := by
  rw [encList_cons, List.length_append, length_frame, length_encIntBin]; ring
theorem length_le_encList (l : List ℤ) : l.length ≤ (encList encIntBin l).length := by
  induction l with
  | nil => simp
  | cons z l ih => rw [length_encList_cons]; simp; omega
def vRP : ℕ := 33
def vEND : ℕ := 34
def vCNT : ℕ := 35
def vSG : ℕ := 36
def vV : ℕ := 37
def vP2 : ℕ := 38
def vB : ℕ := 19
def bitSt : St := sq [.asg vV (.add (.v vV) (.mul (.sub (.rd (.add (.v vRP) (.c 1))) (.c 1)) (.v vP2))),
  .asg vP2 (.add (.v vP2) (.v vP2)), .asg vRP (.add (.v vRP) (.c 2))]
def innerLoop : St := .loop (.c 2) (.rd (.v vRP)) bitSt
def framePre : St := sq [.asg vSG (.rd (.add (.v vRP) (.c 1))), .asg vRP (.add (.v vRP) (.c 2)),
  .asg vV (.c 0), .asg vP2 (.c 1)]
def framePost : St := sq [.asg vRP (.add (.v vRP) (.c 1)),
  St.ifLe (.c 2) (.v vSG) (.asg vV (.sub (.c 0) (.v vV))), .asg vCNT (.add (.v vCNT) (.c 1)),
  .wr (.add (.v vB) (.v vCNT)) (.v vV)]
def frameSt : St := .seq framePre (.seq innerLoop framePost)
def decInit : St := sq [.asg vRP (.v vOB), .asg vEND (.add (.v vOB) (.v vOC)),
  .asg vB (.add (.v vEND) (.c 1)), .asg vCNT (.c 0)]
def decSt : St := .seq decInit (.seq (.loop (.add (.v vRP) (.c 1)) (.v vEND) frameSt)
  (.wr (.v vB) (.v vCNT)))
def Buf (σ : ℕ → ℤ) (DB : ℕ) (pre : List ℤ) : Prop :=
  ∀ i (h : i < pre.length), σ (DB + 1 + i) = pre[i]
def IInv (E : ℕ) (pre : List ℤ) (sg : ℕ) (bz : List Bool) (rest : List ℤ) (j : ℕ)
    (σ : ℕ → ℤ) : Prop :=
  ∃ done rem : List Bool, ∃ rp : ℕ, bz = done ++ rem ∧ rem.length = j ∧ σ vRP = rp ∧ 40 ≤ rp ∧
    rp + (frame rem ++ encList encIntBin rest).length = E ∧
    WordAt σ rp (frame rem ++ encList encIntBin rest) ∧ σ vV = bval done ∧
    σ vP2 = ((2 ^ done.length : ℕ) : ℤ) ∧ σ vEND = E ∧ σ vB = E + 1 ∧ σ vCNT = pre.length ∧
    Buf σ (E + 1) pre ∧ σ vSG = sg ∧ bz.length ≤ E
theorem bitSt_wp {W E : ℕ} (pre : List ℤ) (sg : ℕ) (bz : List Bool) (rest : List ℤ) (j : ℕ)
    (σ : ℕ → ℤ) (hW : 4 * 2 ^ E + 4 * E + 64 < 2 ^ W) (h : IInv E pre sg bz rest (j + 1) σ) :
    wp W bitSt (IInv E pre sg bz rest j) σ := by
  obtain ⟨done, rem, rp, hbz, hlen, hrp, h40, hE, hw, hv, hp2, hend, hb, hcnt, hbuf, hsg, hbzE⟩ := h
  obtain ⟨b, rem', rfl⟩ : ∃ b rem', rem = b :: rem' := by
    cases rem with
    | nil => simp at hlen
    | cons b rem' => exact ⟨b, rem', rfl⟩
  rw [frame_cons, List.cons_append, List.cons_append, wordAt_cons, wordAt_cons] at hw
  obtain ⟨hw1, hw2, hw3⟩ := hw
  simp only [frame_cons, List.cons_append, List.length_cons, List.length_append] at hE
  have hdl : done.length + 1 ≤ E := by
    have := length_frame rem'
    have : bz.length = done.length + (rem'.length + 1) := by rw [hbz]; simp
    omega
  have hpow : 2 ^ done.length ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  have hbv := bval_lt done
  have hscb := sc_le (some b)
  have hsc1 : 1 ≤ sc (some b) := by cases b <;> simp [sc]
  have hcell : σ (rp + 1) = sc (some b) := hw2
  have hval : ((bval done : ℕ) : ℤ) + ((sc (some b) : ℤ) - 1) * ((2 ^ done.length : ℕ) : ℤ) =
      ((bval (done ++ [b]) : ℕ) : ℤ) := by
    rw [bval_append_single]; cases b <;> simp [sc]
  have hb2 : bval (done ++ [b]) < 2 ^ (done.length + 1) := by
    have := bval_lt (done ++ [b]); simpa using this
  have hpow2 : 2 ^ (done.length + 1) ≤ 2 * 2 ^ E := by
    rw [pow_succ]; omega
  have hmul : (((sc (some b) : ℤ) - 1) * ((2 ^ done.length : ℕ) : ℤ)).natAbs ≤ 2 ^ done.length := by
    cases b <;> simp [sc]
  simp only [vV, vP2, vRP, vEND, vB, vCNT, vSG] at hrp hv hp2 hend hb hcnt hsg
  simp only [bitSt, sq, wp, Ex.ok, Ex.eval, vV, vP2, vRP, Function.update_apply, hrp, hv, hp2,
    show ((rp : ℤ) + 1).toNat = rp + 1 by omega, hcell, hval]
  simp only [Nat.reduceEqDiff, ite_false]
  constructorm* _ ∧ _
  all_goals first
    | omega
    | (norm_num; done)
    | (simp only [Int.natAbs_natCast]; omega)
    | (rw [← Nat.cast_add, Int.natAbs_natCast]; omega)
    | (simp; omega)
    | skip
  have VS : ∀ x, x = vRP ∨ x = vV ∨ x = vP2 ∨ x = vEND ∨ x = vB ∨ x = vCNT ∨ x = vSG → True :=
    fun _ _ => trivial
  clear VS
  refine ⟨done ++ [b], rem', rp + 2, by simp [hbz], by simpa using hlen, by simp [vRP], by omega, ?_, ?_,
    by simp [vV], ?_, by simp [Function.update_apply, vEND, hend], by simp [Function.update_apply, vB, hb],
    by simp [Function.update_apply, vCNT, hcnt], ?_, by simp [Function.update_apply, vSG, hsg], hbzE⟩
  · rw [List.length_append]; omega
  · refine wordAt_upd (wordAt_upd (wordAt_upd ?_ _ _ (by omega)) _ _ (by omega)) _ _ (by omega)
    rw [show rp + 2 = rp + 1 + 1 by omega]; exact hw3
  · simp [vP2]; push_cast; ring
  · intro i hi
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hbuf i hi
def OInv (E : ℕ) (L : List ℤ) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∃ pre rest : List ℤ, ∃ rp : ℕ, L = pre ++ rest ∧ rest.length = j ∧ σ vRP = rp ∧ 40 ≤ rp ∧
    rp + (encList encIntBin rest).length = E ∧ WordAt σ rp (encList encIntBin rest) ∧
    σ vEND = E ∧ σ vB = E + 1 ∧ σ vCNT = pre.length ∧ Buf σ (E + 1) pre
def OSpec (E : ℕ) (L pre : List ℤ) (z : ℤ) (rest : List ℤ) (rp : ℕ) (σ : ℕ → ℤ) : Prop :=
  L = pre ++ z :: rest ∧ σ vRP = rp ∧ 40 ≤ rp ∧ rp + (encList encIntBin (z :: rest)).length = E ∧
    WordAt σ rp (encList encIntBin (z :: rest)) ∧ σ vEND = E ∧ σ vB = E + 1 ∧
    σ vCNT = pre.length ∧ Buf σ (E + 1) pre
theorem framePre_wp {W E : ℕ} (L pre : List ℤ) (z : ℤ) (rest : List ℤ) (rp : ℕ) (σ : ℕ → ℤ)
    (hW : 4 * 2 ^ E + 4 * E + 64 < 2 ^ W) (h : OSpec E L pre z rest rp σ) :
    wp W framePre (IInv E pre (sc (some (decide (z < 0)))) z.natAbs.bits rest z.natAbs.bits.length) σ := by
  obtain ⟨hL, hrp, h40, hE, hw, hend, hb, hcnt, hbuf⟩ := h
  rw [encList_cons, encIntBin_apply, frame_cons] at hw hE
  simp only [List.cons_append, List.length_cons] at hE
  rw [List.cons_append, List.cons_append, wordAt_cons, wordAt_cons] at hw
  obtain ⟨_, hw2, hw3⟩ := hw
  have hfl := length_frame z.natAbs.bits
  simp only [List.length_append] at hE
  simp only [vV, vP2, vRP, vEND, vB, vCNT, vSG] at hrp hend hb hcnt
  have hsc := sc_le (some (decide (z < 0)))
  simp only [framePre, sq, wp, Ex.ok, Ex.eval, vV, vP2, vRP, vSG, Function.update_apply, hrp,
    show ((rp : ℤ) + 1).toNat = rp + 1 by omega, hw2]
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  constructorm* _ ∧ _
  all_goals first
    | omega
    | (norm_num; done)
    | (simp only [Int.natAbs_natCast]; omega)
    | (simp; omega)
    | skip
  refine ⟨[], z.natAbs.bits, rp + 2, by simp, rfl, by simp [vRP], by omega, ?_, ?_,
    by simp [vV, bval], by simp [vP2], by simp [Function.update_apply, vEND, hend],
    by simp [Function.update_apply, vB, hb], by simp [Function.update_apply, vCNT, hcnt], ?_,
    by simp [vSG], by omega⟩
  · rw [List.length_append]; omega
  · refine wordAt_upd (wordAt_upd (wordAt_upd (wordAt_upd ?_ _ _ (by omega)) _ _ (by omega)) _ _
      (by omega)) _ _ (by omega)
    rw [show rp + 2 = rp + 1 + 1 by omega]; exact hw3
  · intro i hi
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hbuf i hi
theorem post_oinv {E : ℕ} (L pre : List ℤ) (z : ℤ) (rest : List ℤ) (rp : ℕ) (σ1 : ℕ → ℤ)
    (hL : L = pre ++ z :: rest) (h40 : 40 ≤ rp) (hE : rp + 1 + (encList encIntBin rest).length = E)
    (h33 : σ1 33 = rp + 1) (h34 : σ1 34 = E) (h19 : σ1 19 = E + 1) (h35 : σ1 35 = pre.length + 1)
    (hw : WordAt σ1 (rp + 1) (encList encIntBin rest)) (hbuf : Buf σ1 (E + 1) pre) (v : ℤ)
    (hv : v = z) :
    OInv E L rest.length (Function.update σ1 (((E : ℤ) + 1 + ((pre.length : ℤ) + 1)).toNat) v) := by
  have hA : (((E : ℤ) + 1 + ((pre.length : ℤ) + 1)).toNat) = E + 1 + 1 + pre.length := by omega
  rw [hA]
  refine ⟨pre ++ [z], rest, rp + 1, by simp [hL], rfl, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [vRP]; rw [Function.update_of_ne (by omega)]; exact_mod_cast h33
  · exact wordAt_upd hw _ _ (by omega)
  · simp only [vEND]; rw [Function.update_of_ne (by omega)]; exact h34
  · simp only [vB]; rw [Function.update_of_ne (by omega)]; exact h19
  · simp only [vCNT]; rw [Function.update_of_ne (by omega)]; simp [h35]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hip : i < pre.length
    · rw [Function.update_of_ne (by omega), hbuf i hip, List.getElem_append_left hip]
    · have : i = pre.length := by omega
      subst this
      rw [show E + 1 + 1 + pre.length = E + 1 + 1 + pre.length from rfl, Function.update_self]
      simp [hv]
theorem framePost_wp {W E : ℕ} (L pre : List ℤ) (z : ℤ) (rest : List ℤ) (σ : ℕ → ℤ)
    (hW : 4 * 2 ^ E + 4 * E + 64 < 2 ^ W) (hL : L = pre ++ z :: rest) (hLE : L.length ≤ E)
    (h : IInv E pre (sc (some (decide (z < 0)))) z.natAbs.bits rest 0 σ) :
    wp W framePost (OInv E L rest.length) σ := by
  obtain ⟨done, rem, rp, hbz, hlen, hrp, h40, hE, hw, hv, hp2, hend, hb, hcnt, hbuf, hsg, hbzE⟩ := h
  rw [List.length_eq_zero_iff] at hlen
  subst hlen
  rw [List.append_nil] at hbz
  rw [← hbz, bval_bits] at hv
  rw [frame_nil, List.singleton_append, wordAt_cons] at hw
  obtain ⟨_, hw2⟩ := hw
  simp only [frame_nil, List.singleton_append, List.length_cons] at hE
  have hzE : z.natAbs ≤ 2 ^ E := by
    have := Nat.lt_two_pow_self (n := z.natAbs)
    have h1 : z.natAbs.size ≤ E := by
      have := length_encIntBin z; rw [encIntBin_apply] at this; simp at this; omega
    have := Nat.lt_size_self z.natAbs
    have : 2 ^ z.natAbs.size ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) h1
    omega
  have hpl : pre.length + 1 ≤ E := by
    rw [hL] at hLE; simp at hLE; omega
  simp only [vV, vP2, vRP, vEND, vB, vCNT, vSG] at hrp hend hb hcnt hsg hv
  by_cases hz : z < 0
  · have hsg2 : σ 36 = 2 := by rw [hsg]; simp [hz, sc]
    simp only [framePost, sq, St.ifLe, wp, Ex.ok, Ex.eval, vV, vP2, vRP, vSG, vCNT, vB,
      Function.update_apply, hrp, hsg2, hv, hcnt, hb]
    simp only [Nat.reduceEqDiff, ite_false, ite_true, le_refl, true_implies, not_true_eq_false,
      false_implies, and_true]
    constructorm* _ ∧ _
    all_goals first
      | omega
      | (norm_num; done)
      | (simp only [Int.natAbs_natCast]; omega)
      | (simp; omega)
      | skip
    refine post_oinv L pre z rest rp _ hL h40 (by omega) (by simp) (by simp [hend]) (by simp [hb])
      (by simp) ?_ ?_ _ (by omega)
    · refine wordAt_upd (wordAt_upd (wordAt_upd hw2 _ _ (by omega)) _ _ (by omega)) _ _ (by omega)
    · intro i hi
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hbuf i hi
  · have hsg1 : σ 36 = 1 := by rw [hsg]; simp [hz, sc]
    simp only [framePost, sq, St.ifLe, wp, Ex.ok, Ex.eval, vV, vRP, vSG, vCNT, vB,
      Function.update_apply, hrp, hsg1, hv, hcnt, hb]
    simp only [Nat.reduceEqDiff, ite_false, ite_true, le_refl, true_implies, not_true_eq_false,
      false_implies, and_true, show ¬ ((2 : ℤ) ≤ 1) by norm_num, true_and, not_false_eq_true]
    constructorm* _ ∧ _
    all_goals first
      | omega
      | (norm_num; done)
      | (simp only [Int.natAbs_natCast]; omega)
      | (simp; omega)
      | skip
    refine post_oinv L pre z rest rp _ hL h40 (by omega) (by simp) (by simp [hend]) (by simp [hb])
      (by simp) ?_ ?_ _ (by omega)
    · refine wordAt_upd (wordAt_upd hw2 _ _ (by omega)) _ _ (by omega)
    · intro i hi
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hbuf i hi
theorem SHT_exists_pre {W : ℕ} {α : Type*} {s : St} {P : α → (ℕ → ℤ) → Prop}
    {Q : (ℕ → ℤ) → Prop} {T : ℕ} (h : ∀ x, SHT W s (P x) Q T) : SHT W s (fun σ => ∃ x, P x σ) Q T :=
  fun σ ⟨x, hx⟩ => h x σ hx
theorem SHT_false {W : ℕ} {s : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ} (h : ∀ σ, ¬ P σ) :
    SHT W s P Q T := fun σ hσ => absurd hσ (h σ)
def frameCost (E : ℕ) : ℕ :=
  framePre.cost + ((Ex.c 2).size + (Ex.rd (.v vRP)).size +
    (E * (bitSt.cost + ((Ex.c 2).size + (Ex.rd (.v vRP)).size) + 2) + 2) + framePost.cost)
theorem dok_bitSt : bitSt.dok = true := by decide
theorem dok_framePre : framePre.dok = true := by decide
theorem dok_framePost : framePost.dok = true := by decide
theorem frame_sht {W E : ℕ} (L : List ℤ) (hW : 4 * 2 ^ E + 4 * E + 64 < 2 ^ W)
    (hLE : L.length ≤ E) (j : ℕ) :
    SHT W frameSt (OInv E L (j + 1)) (OInv E L j) (frameCost E) := by
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have h2W : 2 < 2 ^ W := by omega
  have key : ∀ x : List ℤ × ℤ × List ℤ × ℕ, x.2.2.1.length = j →
      SHT W frameSt (OSpec E L x.1 x.2.1 x.2.2.1 x.2.2.2) (OInv E L j) (frameCost E) := by
    rintro ⟨pre, z, rest, rp⟩ hj
    simp only at hj ⊢
    by_cases hEq : rp + (encList encIntBin (z :: rest)).length = E
    swap
    · exact SHT_false (fun σ h => hEq h.2.2.2.1)
    by_cases hLeq : L = pre ++ z :: rest
    swap
    · exact SHT_false (fun σ h => hLeq h.1)
    have hbzE : z.natAbs.bits.length ≤ E := by
      rw [encList_cons, List.length_append, length_frame, length_encIntBin] at hEq
      rw [Nat.size_eq_bits_len]; omega
    have h1 : SHT W framePre (OSpec E L pre z rest rp)
        (IInv E pre (sc (some (decide (z < 0)))) z.natAbs.bits rest z.natAbs.bits.length)
        framePre.cost := SHT.of_wp dok_framePre (fun σ h => framePre_wp L pre z rest rp σ hW h) le_rfl
    have h2 := SHT.loop (W := W) (a := .c 2) (b := .rd (.v vRP)) (s := bitSt)
      (IInv E pre (sc (some (decide (z < 0)))) z.natAbs.bits rest) (Tb := bitSt.cost)
      (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun k σ h => by
        obtain ⟨_, _, rp', _, _, hrp, h40, _⟩ := h
        exact ⟨by simp only [Ex.ok]; simpa using h2W, by simp only [Ex.ok, Ex.eval, hrp]; simp [vRP]; omega⟩)
      (fun σ h => by
        obtain ⟨done, rem, rp', _, hlen, hrp, h40, _, hw, _⟩ := h
        rw [List.length_eq_zero_iff] at hlen; subst hlen
        rw [frame_nil, List.singleton_append, wordAt_cons] at hw
        simp only [Ex.eval, hrp, Int.toNat_natCast, hw.1]; simp [sc])
      (fun k σ h => by
        obtain ⟨done, rem, rp', _, hlen, hrp, h40, _, hw, _⟩ := h
        obtain ⟨b, rem', rfl⟩ : ∃ b rem', rem = b :: rem' := by
          cases rem with
          | nil => simp at hlen
          | cons b rem' => exact ⟨b, rem', rfl⟩
        rw [frame_cons, List.cons_append, wordAt_cons] at hw
        simp only [Ex.eval, hrp, Int.toNat_natCast, hw.1]; simp [sc])
      (fun k => SHT.of_wp dok_bitSt (fun σ h => bitSt_wp pre _ _ rest k σ hW h) le_rfl)
      z.natAbs.bits.length
    have h3 : SHT W framePost (IInv E pre (sc (some (decide (z < 0)))) z.natAbs.bits rest 0)
        (OInv E L j) framePost.cost := SHT.of_wp dok_framePost (fun σ h => by
          rw [← hj]
          exact framePost_wp L pre z rest σ hW hLeq hLE h) le_rfl
    refine (h1.seq (h2.seq h3)).mono (fun _ h => h) (fun _ h => h) ?_
    unfold frameCost
    have := Nat.mul_le_mul_right (bitSt.cost + ((Ex.c 2).size + (Ex.rd (.v vRP)).size) + 2) hbzE
    omega
  refine (SHT_exists_pre (P := fun (x : List ℤ × ℤ × List ℤ × ℕ) σ => x.2.2.1.length = j ∧
    OSpec E L x.1 x.2.1 x.2.2.1 x.2.2.2 σ) (fun x => ?_)).mono ?_ (fun _ h => h) le_rfl
  · by_cases hx : x.2.2.1.length = j
    · exact (key x hx).mono (fun σ h => h.2) (fun _ h => h) le_rfl
    · exact SHT_false (fun σ h => hx h.1)
  · rintro σ ⟨pre, rest, rp, hL, hlen, hrp, h40, hE, hw, hend, hb, hcnt, hbuf⟩
    obtain ⟨z, rest', rfl⟩ : ∃ z rest', rest = z :: rest' := by
      cases rest with
      | nil => simp at hlen
      | cons z rest' => exact ⟨z, rest', rfl⟩
    exact ⟨(pre, z, rest', rp), by simpa using hlen, hL, hrp, h40, hE, hw, hend, hb, hcnt, hbuf⟩
def PostB (W : ℕ) (out : List ℤ) (σ : ℕ → ℤ) : Prop :=
  ∃ B : ℕ, σ 19 = B ∧ out.length < B ∧ 16 ≤ B ∧ 2 * B + 16 < 2 ^ W ∧ σ B = out.length ∧
    ∀ i, i < out.length → σ (B + 1 + i) = out.getD i 0
def DecPre (OB : ℕ) (out : List Bool) (σ : ℕ → ℤ) : Prop :=
  σ vOB = OB ∧ σ vOC = out.length ∧ WordAt σ OB out ∧ 40 ≤ OB
def decLoop : St := .loop (.add (.v vRP) (.c 1)) (.v vEND) frameSt
def decCost (E n : ℕ) : ℕ :=
  decInit.cost + ((Ex.add (.v vRP) (.c 1)).size + (Ex.v vEND).size +
    (n * (frameCost E + ((Ex.add (.v vRP) (.c 1)).size + (Ex.v vEND).size) + 2) + 2) +
    ((Ex.v vB).size + (Ex.v vCNT).size + 1))
theorem dok_decInit : decInit.dok = true := by decide
theorem decSt_sht {W : ℕ} (L : List ℤ) (OB : ℕ)
    (hW : 4 * 2 ^ (OB + (encList encIntBin L).length) + 4 * (OB + (encList encIntBin L).length) + 64
      < 2 ^ W) :
    SHT W decSt (DecPre OB (encList encIntBin L)) (PostB W L)
      (decCost (OB + (encList encIntBin L).length) L.length) := by
  set E := OB + (encList encIntBin L).length with hEdef
  have hLE : L.length ≤ E := by have := length_le_encList L; omega
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have h1 : SHT W decInit (DecPre OB (encList encIntBin L)) (OInv E L L.length) decInit.cost := by
    refine SHT.of_wp dok_decInit (fun σ h => ?_) le_rfl
    obtain ⟨hob, hoc, hw, h40⟩ := h
    simp only [vOB, vOC] at hob hoc
    simp only [decInit, sq, wp, Ex.ok, Ex.eval, vRP, vEND, vB, vCNT, vOB, vOC,
      Function.update_apply, hob, hoc]
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    constructorm* _ ∧ _
    all_goals first
      | omega
      | (norm_num; done)
      | (simp only [Int.natAbs_natCast]; omega)
      | (simp; omega)
      | skip
    refine ⟨[], L, OB, by simp, rfl, by simp [vRP], h40, by omega, ?_, by simp [vEND, hEdef],
      by simp [vB, hEdef],
      by simp [vCNT], fun i hi => by simp at hi⟩
    refine wordAt_upd (wordAt_upd (wordAt_upd (wordAt_upd hw _ _ (by omega)) _ _ (by omega)) _ _
      (by omega)) _ _ (by omega)
  have h2 := SHT.loop (W := W) (a := .add (.v vRP) (.c 1)) (b := .v vEND) (s := frameSt)
    (OInv E L) (Tb := frameCost E) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun k σ h => by
      obtain ⟨_, _, rp, _, _, hrp, h40, hE, _⟩ := h
      exact ⟨⟨by simp [Ex.ok, vRP], by simp only [Ex.ok]; simpa using hW0, by
        simp only [Ex.eval, hrp]; omega⟩, by simp [Ex.ok, vEND]⟩)
    (fun σ h => by
      obtain ⟨_, rest, rp, _, hlen, hrp, h40, hE, _, hend, _⟩ := h
      rw [List.length_eq_zero_iff] at hlen; subst hlen
      simp only [Ex.eval, hrp, hend]; simp at hE; omega)
    (fun k σ h => by
      obtain ⟨_, rest, rp, _, hlen, hrp, h40, hE, _, hend, _⟩ := h
      obtain ⟨z, rest', rfl⟩ : ∃ z rest', rest = z :: rest' := by
        cases rest with
        | nil => simp at hlen
        | cons z rest' => exact ⟨z, rest', rfl⟩
      rw [length_encList_cons] at hE
      simp only [Ex.eval, hrp, hend]; omega)
    (fun k => frame_sht L (by omega) hLE k) L.length
  have h3 : SHT W (.wr (.v vB) (.v vCNT)) (OInv E L 0) (PostB W L)
      ((Ex.v vB).size + (Ex.v vCNT).size + 1) := by
    refine SHT.wr (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ h => ?_)
    obtain ⟨pre, rest, rp, hL, hlen, hrp, h40, hE, _, hend, hb, hcnt, hbuf⟩ := h
    rw [List.length_eq_zero_iff] at hlen; subst hlen
    rw [List.append_nil] at hL; subst hL
    simp only [Ex.ok, Ex.eval, hb, hcnt]
    refine ⟨by simp [vB], by simp [vCNT], by omega, ⟨E + 1, ?_, by omega, by omega, by omega, ?_, ?_⟩⟩
    · rw [Function.update_of_ne (by omega)]; have : σ 19 = (E : ℤ) + 1 := hb
      rw [this]; push_cast; ring
    · rw [show ((E : ℤ) + 1).toNat = E + 1 by omega, Function.update_self]
    · intro i hi
      rw [show ((E : ℤ) + 1).toNat = E + 1 by omega, Function.update_of_ne (by omega), hbuf i hi,
        List.getD_eq_getElem _ _ hi]
  exact (h1.seq (h2.seq h3)).mono (fun _ h => h) (fun _ h => h) (by unfold decCost; omega)
end TM2RAM


end DNAp4

section DNAp5
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def vJ : ℕ := 40
def vP : ℕ := 41
def vZv : ℕ := 42
def vA : ℕ := 43
def WD (fr : Bool) (w : List Bool) : List Bool := if fr then w.flatMap (fun b => [true, b]) else w
@[simp] theorem WD_nil (fr : Bool) : WD fr [] = [] := by cases fr <;> rfl
theorem WD_append (fr : Bool) (u v : List Bool) : WD fr (u ++ v) = WD fr u ++ WD fr v := by
  cases fr <;> simp [WD]
theorem WD_cons (fr : Bool) (b : Bool) (u : List Bool) : WD fr (b :: u) = WD fr [b] ++ WD fr u := by
  rw [← WD_append]; rfl
theorem length_WD (fr : Bool) (w : List Bool) : (WD fr w).length ≤ 2 * w.length := by
  cases fr
  · simp [WD]; omega
  · simp only [WD, if_true]
    induction w with
    | nil => simp
    | cons b w ih => simp at ih ⊢; omega
def emit1 (e : Ex) : St := .seq (.wr (.v vP) e) (.asg vP (.add (.v vP) (.c 1)))
def emitS (fr : Bool) (e : Ex) : St := if fr then .seq (emit1 (.c 2)) (emit1 e) else emit1 e
def WS (IW : ℕ) (acc : List Bool) (σ : ℕ → ℤ) : Prop :=
  σ vIW = IW ∧ σ vP = IW + 1 + acc.length ∧ σ IW = 0 ∧ WordAt σ (IW + 1) acc ∧
    ∀ a, IW + 1 + acc.length ≤ a → σ a = 0
theorem emit1_wp {W IW : ℕ} {acc : List Bool} {σ : ℕ → ℤ} (e : Ex) (b : Bool)
    (hWS : WS IW acc σ) (hIW : 50 ≤ IW) (hok : e.ok W σ) (hev : e.eval σ = sc (some b))
    (hW : IW + 2 + acc.length < 2 ^ W) (R : (ℕ → ℤ) → Prop)
    (hR : ∀ σ', WS IW (acc ++ [b]) σ' → (∀ a, a < IW → a ≠ vP → σ' a = σ a) → R σ') :
    wp W (emit1 e) R σ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hWS
  simp only [emit1, wp, Ex.ok, Ex.eval, h2, hev]
  have hA : ((IW : ℤ) + 1 + (acc.length : ℤ)).toNat = IW + 1 + acc.length := by omega
  rw [hA]
  refine ⟨by simp [vP], hok, by omega, ?_⟩
  rw [Function.update_of_ne (show vP ≠ IW + 1 + acc.length by simp [vP]; omega), h2]
  refine ⟨by simp [vP], ⟨by simp [vP], by simp only [Int.natAbs_one]; omega, by omega⟩, ?_⟩
  apply hR
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by simp [vP, vIW]), Function.update_of_ne (by simp [vIW]; omega)]
      exact h1
    · simp; ring
    · rw [Function.update_of_ne (by simp [vP]; omega), Function.update_of_ne (by omega)]; exact h3
    · rw [wordAt_append]
      refine ⟨?_, ?_⟩
      · refine wordAt_upd (wordAt_upd h4 _ _ (by omega)) _ _ (by simp [vP]; omega)
      · intro j hj
        simp at hj; subst hj
        rw [Function.update_of_ne (by simp [vP]; omega)]; simp
    · intro a ha
      simp at ha
      rw [Function.update_of_ne (by simp [vP]; omega), Function.update_of_ne (by omega)]
      exact h5 a (by omega)
  · intro a ha hne
    rw [Function.update_of_ne hne, Function.update_of_ne (by omega)]
theorem emitS_wp {W IW : ℕ} {acc : List Bool} {σ : ℕ → ℤ} (fr : Bool) (e : Ex) (b : Bool)
    (hWS : WS IW acc σ) (hIW : 50 ≤ IW) (hok : e.ok W σ) (hev : e.eval σ = sc (some b))
    (he : ∀ σ', (∀ a, a < IW → a ≠ vP → σ' a = σ a) → e.ok W σ' ∧ e.eval σ' = e.eval σ)
    (hW : IW + 3 + acc.length < 2 ^ W) (R : (ℕ → ℤ) → Prop)
    (hR : ∀ σ', WS IW (acc ++ WD fr [b]) σ' → (∀ a, a < IW → a ≠ vP → σ' a = σ a) → R σ') :
    wp W (emitS fr e) R σ := by
  cases fr
  · simp only [emitS, Bool.false_eq_true, if_false]
    exact emit1_wp e b hWS hIW hok hev (by omega) R (fun σ' h1 h2 => hR σ' (by simpa [WD] using h1) h2)
  · simp only [emitS, if_true, wp]
    refine emit1_wp (.c 2) true hWS hIW (by simp [Ex.ok]; omega) (by simp [Ex.eval, sc]) (by omega) _
      (fun σ1 h1 h1' => ?_)
    obtain ⟨hok', hev'⟩ := he σ1 h1'
    refine emit1_wp e b h1 hIW hok' (by rw [hev', hev]) (by simp; omega) R (fun σ2 h2 h2' => ?_)
    refine hR σ2 (by simpa [WD] using h2) (fun a ha hne => by rw [h2' a ha hne, h1' a ha hne])
def bitEmit (fr : Bool) : St :=
  sq [emitS fr (.c 2), emitS fr (.add (.mod (.v vA) (.c 2)) (.c 1)), .asg vA (.div (.v vA) (.c 2))]
def BInv (fr : Bool) (IW : ℕ) (T : List Bool) (σ0 : ℕ → ℤ) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∃ a : ℕ, ∃ acc : List Bool, a.bits.length = j ∧ σ vA = a ∧ WS IW acc σ ∧
    acc ++ WD fr (a.bits.flatMap (fun b => [true, b])) = T ∧
    ∀ x, x < IW → x ≠ vP → x ≠ vA → σ x = σ0 x
theorem bitEmit_wp {W IW : ℕ} (fr : Bool) (T : List Bool) (σ0 : ℕ → ℤ) (j : ℕ) (σ : ℕ → ℤ)
    (hIW : 50 ≤ IW) (hW : IW + 3 + T.length + 2 ^ (j + 1) < 2 ^ W) (h : BInv fr IW T σ0 (j + 1) σ) :
    wp W (bitEmit fr) (BInv fr IW T σ0 j) σ := by
  obtain ⟨a, acc, hlen, hA, hWS, hT, hag⟩ := h
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at hlen
    · exact h
  have hbits := bits_pos a ha
  have hlen' : (a / 2).bits.length = j := by rw [hbits] at hlen; simpa using hlen
  have ha2 : a < 2 ^ (j + 1) := by
    have := Nat.lt_size_self a; rw [Nat.size_eq_bits_len] at hlen; rw [hlen] at this; exact this
  have hTlen : acc.length + 3 ≤ T.length + 3 := by rw [← hT]; simp
  simp only [bitEmit, sq, wp]
  have hW2 : a < 2 ^ W := by omega
  refine emitS_wp fr (.c 2) true hWS hIW (by simp [Ex.ok]; omega) (by simp [Ex.eval, sc])
    (fun σ' _ => ⟨by simp [Ex.ok]; omega, rfl⟩) (by omega) _ (fun σ1 h1 h1' => ?_)
  have hA1 : σ1 vA = a := by rw [h1' vA (by simp [vA]; omega) (by simp [vA, vP]), hA]
  have hmod : a % 2 + 1 = sc (some (decide (a % 2 = 1))) := by
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h, sc]
  have hacc1 : (acc ++ WD fr [true]).length + 3 ≤ T.length + 3 := by
    rw [← hT, hbits]; simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_append]
    rw [show (true :: decide (a % 2 = 1) :: (a / 2).bits.flatMap fun b => [true, b]) =
      [true] ++ ([decide (a % 2 = 1)] ++ (a / 2).bits.flatMap fun b => [true, b]) by rfl,
      WD_append, WD_append]; simp <;> omega
  refine emitS_wp fr _ (decide (a % 2 = 1)) h1 hIW ?_ ?_ ?_ (by omega) _ (fun σ2 h2 h2' => ?_)
  · simp only [Ex.ok, Ex.eval, hA1]
    refine ⟨⟨by simp [vA], by show 2 < 2 ^ W; omega, ?_⟩, by show 1 < 2 ^ W; omega, ?_⟩
    · have : ((a : ℤ) % 2).natAbs ≤ 1 := by omega
      omega
    · omega
  · simp only [Ex.eval, hA1]; rw [← hmod]; push_cast; omega
  · intro σ' h'
    have : σ' vA = σ1 vA := h' vA (by simp [vA]; omega) (by simp [vA, vP])
    simp only [Ex.ok, Ex.eval, this]
    simp only [hA1]
    exact ⟨⟨⟨by simp [vA], by show 2 < 2 ^ W; omega, by omega⟩, by show 1 < 2 ^ W; omega, by omega⟩, trivial⟩
  have hA2 : σ2 vA = a := by rw [h2' vA (by simp [vA]; omega) (by simp [vA, vP]), hA1]
  simp only [Ex.ok, Ex.eval, hA2]
  refine ⟨by simp [vA], ⟨by simp [vA], by show 2 < 2 ^ W; omega, by omega⟩, ?_⟩
  refine ⟨a / 2, acc ++ WD fr [true] ++ WD fr [decide (a % 2 = 1)], hlen', ?_, ?_, ?_, ?_⟩
  · rw [Function.update_self]; push_cast; omega
  · obtain ⟨g1, g2, g3, g4, g5⟩ := h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by simp [vA, vIW])]; exact g1
    · rw [Function.update_of_ne (by simp [vA, vP])]; exact g2
    · rw [Function.update_of_ne (by simp [vA]; omega)]; exact g3
    · exact wordAt_upd g4 _ _ (by simp [vA]; omega)
    · intro x hx; rw [Function.update_of_ne (by simp [vA]; omega)]; exact g5 x hx
  · rw [← hT, hbits]
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc]
    rw [show (true :: decide (a % 2 = 1) :: (a / 2).bits.flatMap fun b => [true, b]) =
      [true] ++ ([decide (a % 2 = 1)] ++ (a / 2).bits.flatMap fun b => [true, b]) by rfl,
      WD_append, WD_append]
  · intro x hx h1x h2x
    rw [Function.update_of_ne h2x, h2' x hx h1x, h1' x hx h1x]
    exact hag x hx h1x h2x
theorem WS_upd {IW : ℕ} {acc : List Bool} {σ : ℕ → ℤ} (h : WS IW acc σ) (x : ℕ) (v : ℤ)
    (hx : x < IW) (h1 : x ≠ vIW) (h2 : x ≠ vP) : WS IW acc (Function.update σ x v) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  refine ⟨?_, ?_, ?_, wordAt_upd g4 _ _ (by omega), ?_⟩
  · rw [Function.update_of_ne (Ne.symm h1)]; exact g1
  · rw [Function.update_of_ne (Ne.symm h2)]; exact g2
  · rw [Function.update_of_ne (by omega)]; exact g3
  · intro a ha; rw [Function.update_of_ne (by omega)]; exact g5 a ha
theorem encList_append (u v : List ℤ) :
    encList encIntBin (u ++ v) = encList encIntBin u ++ encList encIntBin v := by
  induction u with
  | nil => simp
  | cons z u ih => rw [List.cons_append, encList_cons, encList_cons, ih, List.append_assoc]
theorem encList_take_succ (I : List ℤ) (m : ℕ) (h : m < I.length) :
    encList encIntBin (I.take (m + 1)) =
      encList encIntBin (I.take m) ++ frame (encIntBin (I.getD m 0)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, encList_append,
    encList_cons, encList_nil, List.append_nil, List.getD_eq_getElem _ _ h]
theorem length_encList_take (I : List ℤ) (m : ℕ) :
    (encList encIntBin (I.take m)).length ≤ (encList encIntBin I).length := by
  conv_rhs => rw [← List.take_append_drop m I]
  rw [encList_append, List.length_append]; omega
theorem getD_mem (I : List ℤ) (m : ℕ) (h : m < I.length) : I.getD m 0 ∈ I := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
theorem natAbs_lt_bitSize (I : List ℤ) (z : ℤ) (hz : z ∈ I) : z.natAbs < 2 ^ bitSize I :=
  lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num)
    (size_le_bitSize_of_mem I z hz))
def Tm (fr : Bool) (I : List ℤ) (m : ℕ) : List Bool :=
  WD fr (encList encIntBin (I.take m)) ++ WD fr [true] ++ WD fr [decide (I.getD m 0 < 0)] ++
    WD fr ((I.getD m 0).natAbs.bits.flatMap fun b => [true, b])
theorem Tm_false (fr : Bool) (I : List ℤ) (m : ℕ) (h : m < I.length) :
    Tm fr I m ++ WD fr [false] = WD fr (encList encIntBin (I.take (m + 1))) := by
  rw [encList_take_succ I m h, Tm]
  cases fr <;> simp [WD, frame]
theorem length_Tm (fr : Bool) (I : List ℤ) (m : ℕ) (h : m < I.length) :
    (Tm fr I m).length + 1 ≤ 2 * (encList encIntBin I).length := by
  have h1 := congrArg List.length (Tm_false fr I m h)
  have h2 := length_WD fr (encList encIntBin (I.take (m + 1)))
  have h3 := length_encList_take I (m + 1)
  have h4 : 1 ≤ (WD fr [false]).length := by cases fr <;> simp [WD]
  rw [List.length_append] at h1; omega
def ECtx (W : ℕ) (I : List ℤ) (inB IW : ℕ) (σ0 : ℕ → ℤ) : Prop :=
  σ0 16 = I.length ∧ σ0 17 = inB ∧ (∀ j, j < I.length → σ0 (inB + j) = I.getD j 0) ∧
    50 ≤ inB ∧ inB + I.length ≤ IW ∧
    IW + 8 + 2 * (encList encIntBin I).length + 2 ^ (bitSize I + 1) < 2 ^ W
def Agr (IW : ℕ) (σ0 σ : ℕ → ℤ) : Prop :=
  ∀ x, x < IW → x ≠ vP → x ≠ vJ → x ≠ vZv → x ≠ vA → x ≠ vIW → σ x = σ0 x
def EInv (fr : Bool) (IW : ℕ) (I : List ℤ) (σ0 : ℕ → ℤ) (k : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∃ m, m + k = I.length ∧ σ vJ = m ∧ WS IW (WD fr (encList encIntBin (I.take m))) σ ∧ Agr IW σ0 σ
def intHead (fr : Bool) : St :=
  sq [.asg vZv (.rd (.add (.v 17) (.v vJ))), emitS fr (.c 2),
    .ite (.v vZv) (.c (-1)) (emitS fr (.c 2)) (emitS fr (.c 1)),
    .ite (.v vZv) (.c (-1)) (.asg vA (.sub (.c 0) (.v vZv))) (.asg vA (.v vZv))]
def bitLoop (fr : Bool) : St := .loop (.c 1) (.v vA) (bitEmit fr)
def intTail (fr : Bool) : St := sq [emitS fr (.c 1), .asg vJ (.add (.v vJ) (.c 1))]
def intSt (fr : Bool) : St := .seq (intHead fr) (.seq (bitLoop fr) (intTail fr))
def HMid (IW : ℕ) (I : List ℤ) (σ0 : ℕ → ℤ) (k m : ℕ) (σh : ℕ → ℤ) : Prop :=
  m + (k + 1) = I.length ∧ σh vJ = m ∧ Agr IW σ0 σh
theorem intHead_wp {W : ℕ} (fr : Bool) (I : List ℤ) (inB IW : ℕ) (σ0 : ℕ → ℤ)
    (hC : ECtx W I inB IW σ0) (k : ℕ) (σ : ℕ → ℤ) (h : EInv fr IW I σ0 (k + 1) σ) :
    wp W (intHead fr) (fun σ' => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧
      BInv fr IW (Tm fr I p.1) p.2 (I.getD p.1 0).natAbs.bits.length σ') σ := by
  obtain ⟨h16, h17, hin, hinB, hIB, hW⟩ := hC
  obtain ⟨m, hmk, hJ, hWS, hag⟩ := h
  have hm : m < I.length := by omega
  obtain ⟨z, hz⟩ : ∃ z, z = I.getD m 0 := ⟨_, rfl⟩
  have hzI := natAbs_lt_bitSize I z (hz ▸ getD_mem I m hm)
  have hpow : 2 ^ bitSize I ≤ 2 ^ (bitSize I + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTl := length_Tm fr I m hm
  have hIW : 50 ≤ IW := by omega
  have h17' : σ 17 = inB := by rw [hag 17 (by omega) (by simp [vP]) (by simp [vJ]) (by simp [vZv])
    (by simp [vA]) (by simp [vIW]), h17]
  have hinm : σ (inB + m) = z := by
    rw [hag (inB + m) (by omega) (by simp [vP]; omega) (by simp [vJ]; omega) (by simp [vZv]; omega)
      (by simp [vA]; omega) (by simp [vIW]; omega), hin m hm, hz]
  simp only [intHead, sq, wp]
  refine ⟨by simp [vZv], ?_, ?_⟩
  · simp only [Ex.ok, Ex.eval, h17', hJ]
    refine ⟨⟨by norm_num, by simp [vJ], by omega⟩, by omega⟩
  have hev : Ex.eval σ (.rd (.add (.v 17) (.v vJ))) = z := by
    simp only [Ex.eval, h17', hJ]
    rw [show ((inB : ℤ) + m).toNat = inB + m by omega]; exact hinm
  rw [hev]
  set acc0 := WD fr (encList encIntBin (I.take m)) with hacc0
  have hWSa := WS_upd hWS vZv z (by simp [vZv]; omega) (by simp [vZv, vIW]) (by simp [vZv, vP])
  have hl0 : acc0.length + (WD fr [true]).length + (WD fr [decide (z < 0)]).length ≤ (Tm fr I m).length := by
    simp only [Tm, List.length_append, ← hz, hacc0]; omega
  refine emitS_wp fr (.c 2) true hWSa hIW (by simp [Ex.ok]; omega) (by simp [Ex.eval, sc])
    (fun _ _ => ⟨by simp [Ex.ok]; omega, rfl⟩) (by omega) _ (fun σ1 h1 h1' => ?_)
  have hZ1 : σ1 vZv = z := by
    rw [h1' vZv (by simp [vZv]; omega) (by simp [vZv, vP])]; simp
  have K : ∀ σ2 : ℕ → ℤ, WS IW (acc0 ++ WD fr [true] ++ WD fr [decide (z < 0)]) σ2 →
      (∀ a, a < IW → a ≠ vP → σ2 a = σ1 a) →
      wp W (.ite (.v vZv) (.c (-1)) (.asg vA (.sub (.c 0) (.v vZv))) (.asg vA (.v vZv)))
        (fun σ' => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧
          BInv fr IW (Tm fr I p.1) p.2 (I.getD p.1 0).natAbs.bits.length σ') σ2 := by
    intro σ2 h2 h2'
    have hZ2 : σ2 vZv = z := by rw [h2' vZv (by simp [vZv]; omega) (by simp [vZv, vP]), hZ1]
    have F : ∀ v : ℤ, v = z.natAbs →
        (fun σ' => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧
          BInv fr IW (Tm fr I p.1) p.2 (I.getD p.1 0).natAbs.bits.length σ')
          (Function.update σ2 vA v) := by
      intro v hv
      refine ⟨(m, Function.update σ2 vA v), ⟨hmk, ?_, ?_⟩, ?_⟩
      · show Function.update σ2 vA v vJ = m
        rw [Function.update_of_ne (by simp [vA, vJ]), h2' vJ (by simp [vJ]; omega) (by simp [vJ, vP]),
          h1' vJ (by simp [vJ]; omega) (by simp [vJ, vP]), Function.update_of_ne (by simp [vZv, vJ]), hJ]
      · intro x hx p1 p2 p3 p4 p5
        show Function.update σ2 vA v x = σ0 x
        rw [Function.update_of_ne p4, h2' x hx p1, h1' x hx p1, Function.update_of_ne p3]
        exact hag x hx p1 p2 p3 p4 p5
      · refine ⟨z.natAbs, acc0 ++ WD fr [true] ++ WD fr [decide (z < 0)], by rw [hz], ?_, ?_, ?_, ?_⟩
        · show Function.update σ2 vA v vA = _; rw [Function.update_self, hv]
        · exact WS_upd h2 vA v (by simp [vA]; omega) (by simp [vA, vIW]) (by simp [vA, vP])
        · simp only [Tm, hacc0, hz]
        · intro _ _ _ _; rfl
    refine ⟨by simp [Ex.ok, vZv], by show 1 < 2 ^ W; omega, fun hneg => ?_, fun hpos => ?_⟩
    · simp only [Ex.eval, hZ2] at hneg
      refine ⟨by simp [vA], ?_, F _ ?_⟩
      · simp only [Ex.ok, Ex.eval, hZ2]; refine ⟨by norm_num, by simp [vZv], by omega⟩
      · simp only [Ex.eval, hZ2]; omega
    · simp only [Ex.eval, hZ2] at hpos
      refine ⟨by simp [vA], by simp [Ex.ok, vZv], F _ ?_⟩
      simp only [Ex.eval, hZ2]; omega
  refine ⟨by simp [Ex.ok, vZv], by show 1 < 2 ^ W; omega, fun hneg => ?_, fun hpos => ?_⟩
  · simp only [Ex.eval, hZ1] at hneg
    have hd : decide (z < 0) = true := decide_eq_true (by omega)
    refine emitS_wp fr (.c 2) (decide (z < 0)) h1 hIW (by show 2 < 2 ^ W; omega)
      (by rw [hd]; rfl) (fun _ _ => ⟨by show 2 < 2 ^ W; omega, rfl⟩)
      (by rw [List.length_append]; omega) _
      (fun σ2 h2 h2' => K σ2 (by simpa only [List.append_assoc] using h2) h2')
  · simp only [Ex.eval, hZ1] at hpos
    have hd : decide (z < 0) = false := decide_eq_false (by omega)
    refine emitS_wp fr (.c 1) (decide (z < 0)) h1 hIW (by show 1 < 2 ^ W; omega)
      (by rw [hd]; rfl) (fun _ _ => ⟨by show 1 < 2 ^ W; omega, rfl⟩)
      (by rw [List.length_append]; omega) _
      (fun σ2 h2 h2' => K σ2 (by simpa only [List.append_assoc] using h2) h2')
theorem dok_bitEmit (fr : Bool) : (bitEmit fr).dok = true := by cases fr <;> rfl
theorem dok_intHead (fr : Bool) : (intHead fr).dok = true := by cases fr <;> rfl
theorem dok_intTail (fr : Bool) : (intTail fr).dok = true := by cases fr <;> rfl
theorem bits_len_eq_zero {a : ℕ} (h : a.bits.length = 0) : a = 0 :=
  Nat.size_eq_zero.1 (by rw [← Nat.size_eq_bits_len]; exact h)
def loopCost (fr : Bool) (K : ℕ) : ℕ :=
  (Ex.c 1).size + (Ex.v vA).size + (K * ((bitEmit fr).cost + ((Ex.c 1).size + (Ex.v vA).size) + 2) + 2)
theorem bitLoop_sht {W IW : ℕ} (fr : Bool) (T : List Bool) (σ0 : ℕ → ℤ) (K k : ℕ) (hk : k ≤ K)
    (hIW : 50 ≤ IW) (hW : IW + 3 + T.length + 2 ^ K < 2 ^ W) :
    SHT W (bitLoop fr) (BInv fr IW T σ0 k) (BInv fr IW T σ0 0) (loopCost fr K) := by
  have := Nat.one_le_two_pow (n := K)
  have H := SHT.loop (W := W) (a := .c 1) (b := .v vA) (s := bitEmit fr)
    (fun j σ => j ≤ K ∧ BInv fr IW T σ0 j σ) (Tb := (bitEmit fr).cost) (by decide) (by decide)
    (fun _ _ _ => ⟨by show 1 < 2 ^ W; omega, by simp [Ex.ok, vA]⟩)
    (fun σ ⟨_, a, acc, hl, hA, _⟩ => by
      have := bits_len_eq_zero hl; subst this
      simp only [Ex.eval, hA]; norm_num)
    (fun j σ ⟨_, a, acc, hl, hA, _⟩ => by
      have : a ≠ 0 := by rintro rfl; simp at hl
      simp only [Ex.eval, hA]; omega)
    (fun j => SHT.of_wp (dok_bitEmit fr) (fun σ ⟨hj, h⟩ => wp_mono _ (fun σ' h' => ⟨by omega, h'⟩) σ
      (bitEmit_wp fr T σ0 j σ hIW (by
        have : 2 ^ (j + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hj
        omega) h)) le_rfl) k
  exact H.mono (fun σ h => ⟨hk, h⟩) (fun σ h => h.2) (by unfold loopCost; gcongr)
theorem intTail_wp {W : ℕ} (fr : Bool) (I : List ℤ) (inB IW : ℕ) (σ0 : ℕ → ℤ)
    (hC : ECtx W I inB IW σ0) (k m : ℕ) (σh σ : ℕ → ℤ) (hM : HMid IW I σ0 k m σh)
    (h : BInv fr IW (Tm fr I m) σh 0 σ) : wp W (intTail fr) (EInv fr IW I σ0 k) σ := by
  obtain ⟨_, _, _, hinB, hIB, hW⟩ := hC
  have := Nat.one_le_two_pow (n := bitSize I)
  obtain ⟨hmk, hJ, hag⟩ := hM
  obtain ⟨a, acc, hl, hA, hWS, hT, hag2⟩ := h
  have := bits_len_eq_zero hl; subst this
  have hT' : acc = Tm fr I m := by
    rw [← hT]; cases fr <;> simp [WD]
  subst hT'
  have hm : m < I.length := by omega
  have hTl := length_Tm fr I m hm
  have hLe := length_le_encList I
  have hIW : 50 ≤ IW := by omega
  simp only [intTail, sq, wp]
  refine emitS_wp fr (.c 1) false hWS hIW (by show 1 < 2 ^ W; omega) rfl
    (fun _ _ => ⟨by show 1 < 2 ^ W; omega, rfl⟩) (by omega) _ (fun σ1 h1 h1' => ?_)
  have hJ1 : σ1 vJ = m := by
    rw [h1' vJ (by simp [vJ]; omega) (by simp [vJ, vP]), hag2 vJ (by simp [vJ]; omega)
      (by simp [vJ, vP]) (by simp [vJ, vA]), hJ]
  simp only [Ex.ok, Ex.eval, hJ1]
  refine ⟨by simp [vJ], ⟨by simp [vJ], by show 1 < 2 ^ W; omega, by omega⟩, m + 1, by omega,
    by simp, ?_, ?_⟩
  · rw [← Tm_false fr I m hm]
    exact WS_upd h1 vJ _ (by simp [vJ]; omega) (by simp [vJ, vIW]) (by simp [vJ, vP])
  · intro x hx p1 p2 p3 p4 p5
    rw [Function.update_of_ne p2, h1' x hx p1, hag2 x hx p1 p4, hag x hx p1 p2 p3 p4 p5]
def intCost (fr : Bool) (K : ℕ) : ℕ := (intHead fr).cost + (loopCost fr K + (intTail fr).cost)
theorem intSt_sht {W : ℕ} (fr : Bool) (I : List ℤ) (inB IW : ℕ) (σ0 : ℕ → ℤ)
    (hC : ECtx W I inB IW σ0) (k : ℕ) :
    SHT W (intSt fr) (EInv fr IW I σ0 (k + 1)) (EInv fr IW I σ0 k) (intCost fr (bitSize I)) := by
  have hC' := hC
  obtain ⟨_, _, _, hinB, hIB, hW⟩ := hC'
  have H1 : SHT W (intHead fr) (EInv fr IW I σ0 (k + 1))
      (fun σ => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧
        BInv fr IW (Tm fr I p.1) p.2 (I.getD p.1 0).natAbs.bits.length σ) (intHead fr).cost :=
    SHT.of_wp (dok_intHead fr) (fun σ h => intHead_wp fr I inB IW σ0 hC k σ h) le_rfl
  have H3 : SHT W (intTail fr)
      (fun σ => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧ BInv fr IW (Tm fr I p.1) p.2 0 σ)
      (EInv fr IW I σ0 k) (intTail fr).cost :=
    SHT.of_wp (dok_intTail fr) (fun σ ⟨p, hM, hB⟩ =>
      intTail_wp fr I inB IW σ0 hC k p.1 p.2 σ hM hB) le_rfl
  have H2 : SHT W (bitLoop fr)
      (fun σ => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧
        BInv fr IW (Tm fr I p.1) p.2 (I.getD p.1 0).natAbs.bits.length σ)
      (fun σ => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧ BInv fr IW (Tm fr I p.1) p.2 0 σ)
      (loopCost fr (bitSize I)) := by
    apply SHT_exists_pre; intro p
    by_cases hp : HMid IW I σ0 k p.1 p.2
    · have hm : p.1 < I.length := by obtain ⟨h1, _⟩ := hp; omega
      have hk : (I.getD p.1 0).natAbs.bits.length ≤ bitSize I := by
        rw [Nat.size_eq_bits_len]; exact size_le_bitSize_of_mem _ _ (getD_mem I _ hm)
      have hTl := length_Tm fr I p.1 hm
      have hpow : 2 ^ bitSize I ≤ 2 ^ (bitSize I + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact (bitLoop_sht fr (Tm fr I p.1) p.2 (bitSize I) _ hk (by omega) (by omega)).mono
        (fun σ h => h.2) (fun σ h => ⟨p, hp, h⟩) le_rfl
    · exact SHT_false (fun σ h => hp h.1)
  exact H1.seq (H2.seq H3)
def encLoop (fr : Bool) : St := .loop (.add (.v vJ) (.c 1)) (.v 16) (intSt fr)
def encLoopCost (fr : Bool) (K L : ℕ) : ℕ :=
  (Ex.add (.v vJ) (.c 1)).size + (Ex.v 16).size +
    (L * (intCost fr K + ((Ex.add (.v vJ) (.c 1)).size + (Ex.v 16).size) + 2) + 2)
theorem encLoop_sht {W : ℕ} (fr : Bool) (I : List ℤ) (inB IW : ℕ) (σ0 : ℕ → ℤ)
    (hC : ECtx W I inB IW σ0) :
    SHT W (encLoop fr) (EInv fr IW I σ0 I.length) (EInv fr IW I σ0 0)
      (encLoopCost fr (bitSize I) I.length) := by
  have hC' := hC
  obtain ⟨h16, _, _, hinB, hIB, hW⟩ := hC'
  have := Nat.one_le_two_pow (n := bitSize I)
  have hLe := length_le_encList I
  have h16' : ∀ σ, Agr IW σ0 σ → σ 16 = I.length := fun σ hag => by
    rw [hag 16 (by omega) (by simp [vP]) (by simp [vJ]) (by simp [vZv]) (by simp [vA])
      (by simp [vIW]), h16]
  exact SHT.loop (EInv fr IW I σ0) (by decide) (by decide)
    (fun k σ ⟨m, hmk, hJ, _, _⟩ => ⟨by
      simp only [Ex.ok, Ex.eval, hJ]
      exact ⟨by simp [vJ], by show 1 < 2 ^ W; omega, by omega⟩, by simp [Ex.ok]⟩)
    (fun σ ⟨m, hmk, hJ, _, hag⟩ => by simp only [Ex.eval, hJ, h16' σ hag]; omega)
    (fun k σ ⟨m, hmk, hJ, _, hag⟩ => by simp only [Ex.eval, hJ, h16' σ hag]; omega)
    (fun k => intSt_sht fr I inB IW σ0 hC k) I.length
def PreE (I : List ℤ) (inB : ℕ) (σ : ℕ → ℤ) : Prop :=
  σ 16 = I.length ∧ σ 17 = inB ∧ σ 18 = inB + I.length ∧
    (∀ j, j < I.length → σ (inB + j) = I.getD j 0) ∧ ∀ a, inB + I.length ≤ a → σ a = 0
def encHead (VB : ℕ) : St :=
  sq [.asg vIW (.add (.v 18) (.c VB)), .asg vP (.add (.v vIW) (.c 1)), .asg vJ (.c 0)]
def encSt (fr : Bool) (VB : ℕ) : St := .seq (encHead VB) (encLoop fr)
def encCost (fr : Bool) (VB K L : ℕ) : ℕ := (encHead VB).cost + encLoopCost fr K L
theorem encSt_sht {W : ℕ} (fr : Bool) (I : List ℤ) (inB VB : ℕ) (hinB : 50 ≤ inB)
    (hW : inB + I.length + VB + 8 + 2 * (encList encIntBin I).length + 2 ^ (bitSize I + 1) < 2 ^ W) :
    SHT W (encSt fr VB) (PreE I inB)
      (fun σ => ∃ σ0, PreE I inB σ0 ∧ EInv fr (inB + I.length + VB) I σ0 0 σ)
      (encCost fr VB (bitSize I) I.length) := by
  set IW := inB + I.length + VB with hIWd
  have := Nat.one_le_two_pow (n := bitSize I)
  have hd : (encHead VB).dok = true := rfl
  refine SHT.mono (P := fun σ => ∃ σ0, PreE I inB σ0 ∧ σ = σ0) ?_ (fun σ h => ⟨σ, h, rfl⟩)
    (fun σ h => h) le_rfl
  apply SHT_exists_pre; intro σ0
  by_cases hP : PreE I inB σ0
  · have hC : ECtx W I inB IW σ0 := ⟨hP.1, hP.2.1, hP.2.2.2.1, hinB, by omega, by omega⟩
    obtain ⟨h16, h17, h18, hin, hz⟩ := hP
    refine SHT.seq (R := EInv fr IW I σ0 I.length)
      (SHT.of_wp hd (fun σ ⟨_, hσ⟩ => ?_) le_rfl)
      ((encLoop_sht fr I inB IW σ0 hC).mono (fun σ h => h) (fun σ h => ⟨σ0, ⟨h16, h17, h18, hin, hz⟩, h⟩) le_rfl)
    subst hσ
    simp only [encHead, sq, wp, Ex.ok, Ex.eval, h18]
    refine ⟨by simp [vIW], ⟨by simp, by simp only [Int.natAbs_natCast]; omega, by omega⟩, ?_⟩
    simp only [Function.update_self]
    refine ⟨by simp [vP], ⟨by simp [vIW], by simp only [Int.natAbs_one]; omega, by omega⟩, ?_⟩
    refine ⟨by simp [vJ], by simp, 0, by simp, by simp, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [vIW, vJ, vP, hIWd]
      · simp [vJ, vP, hIWd]
      · rw [Function.update_of_ne (by simp [vJ]; omega), Function.update_of_ne (by simp [vP]; omega),
          Function.update_of_ne (by simp [vIW]; omega)]
        exact hz _ (by omega)
      · intro j hj; simp at hj
      · intro a ha
        rw [Function.update_of_ne (by simp [vJ]; omega), Function.update_of_ne (by simp [vP]; omega),
          Function.update_of_ne (by simp [vIW]; omega)]
        exact hz _ (by omega)
    · intro x _ p1 p2 _ _ p5
      rw [Function.update_of_ne p2, Function.update_of_ne p1, Function.update_of_ne p5]
  · exact SHT_false (fun σ h => hP h.1)
end TM2RAM


end DNAp5

section DNAp6
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def WS0 (IW : ℕ) (w : List Bool) (σ : ℕ → ℤ) : Prop :=
  σ IW = 0 ∧ WordAt σ (IW + 1) w ∧ ∀ a, IW + 1 + w.length ≤ a → σ a = 0
section simtail
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q)
noncomputable def simTail (c d : ℕ) : St :=
  .seq (initSt k c d (qc e (some tm.q₀))) (.seq (mainLoop e tm) decSt)
def tailE (k c d n IW : ℕ) : ℕ :=
  (IW + n + 2) + 2 * (k * (c * (n + 1) ^ d + 2)) + c * (n + 1) ^ d
noncomputable def tailCost (c d n IW : ℕ) : ℕ :=
  (initSt k c d (qc e (some tm.q₀))).cost +
    ((1 + 1 + (c * (n + 1) ^ d * ((stepSt e tm).cost + (1 + 1) + 2) + 2)) +
      decCost (tailE k c d n IW) (c * (n + 1) ^ d))
theorem init_linv (c d : ℕ) (w : List Bool) (IW u0 : ℕ) (R : (ℕ → ℤ) → Prop) (hIW : 102 + 2 * k ≤ IW)
    (σ : ℕ → ℤ)
    (h : ∃ σ0, σ0 vN = (w.length : ℤ) ∧ σ0 vIW = (IW : ℤ) ∧ (WS0 IW w σ0 ∧ R σ0) ∧
      InitPost k c d (qc e (some tm.q₀)) σ0 σ) :
    LInv e tm w IW (IW + w.length + 2) (c * (w.length + 1) ^ d + 2) u0 u0 σ := by
  obtain ⟨σ0, hn, hiw, ⟨⟨z1, z2, z3⟩, _⟩, hP⟩ := h
  have hn' : (σ0 vN).toNat = w.length := by rw [hn]; simp
  have hiw' : (σ0 vIW).toNat = IW := by rw [hiw]; simp
  simp only [InitPost, hn', hiw'] at hP
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hP
  set M := c * (w.length + 1) ^ d + 2
  set Z := IW + w.length + 2
  refine ⟨le_rfl, ?_, ?_⟩
  · simp only [Nat.sub_self, MultiTapeTM.runFrom, Function.iterate_zero, id, MultiTapeNTM.initCfg,
      Cfg.init]
    refine ⟨f4, ?_, by rw [f8, hn], by rw [f9, hiw], f3, by rw [f6]; simp, ?_, ?_, ?_, ?_⟩
    · rw [f5]; simp
    · rw [f10 IW hIW]; exact z1
    · rw [f10 _ (by omega)]; exact z3 _ (by omega)
    · intro j hj; rw [f10 _ (by omega)]; exact z2 j hj
    · intro j hj; simp at hj
  · intro i
    simp only [Nat.sub_self, MultiTapeTM.runFrom, Function.iterate_zero, id, MultiTapeNTM.initCfg,
      Cfg.init]
    refine ⟨by rw [f7 i]; simp, fun p hp1 hp2 => ?_⟩
    have hlo := cellA_lo (Z := Z) (M := M) (i := i.val) hp1
    rw [f10 _ (by omega), z3 _ (by omega)]; rfl
theorem simTail_sht {W : ℕ} (c d : ℕ) (w : List Bool) (IW : ℕ) (out : List ℤ)
    (R : (ℕ → ℤ) → Prop) (hIW : 102 + 2 * k ≤ IW)
    (hcomp : tm.Computes w (encList encIntBin out))
    (ht : ∃ u ≤ c * (w.length + 1) ^ d, (tm.runFrom (tm.initCfg w) u).state = none)
    (hW : 4 * 2 ^ tailE k c d w.length IW + 4 * tailE k c d w.length IW + 64 + (w.length + 1) ^ d +
      c + m < 2 ^ W) :
    SHT W (simTail e tm c d)
      (fun σ => σ vN = (w.length : ℤ) ∧ σ vIW = (IW : ℤ) ∧ WS0 IW w σ ∧ R σ)
      (PostB W out) (tailCost e tm c d w.length IW) := by
  set n := w.length with hn
  set U := c * (n + 1) ^ d with hU
  set M := U + 2 with hM
  set Z := IW + n + 2 with hZ
  set E := tailE k c d n IW with hE
  have hE' : E = Z + 2 * (k * M) + U := rfl
  have hE2 : E < 2 ^ E := Nat.lt_two_pow_self
  have hkM : (2 * k + 2) * M = 2 * (k * M) + 2 * M := by ring
  have hq0 : qc e (some tm.q₀) ≤ m := qc_le e _
  have hL : Lay k m n IW Z M W := ⟨hIW, rfl, by omega, by omega⟩
  have hex : ∃ u, (tm.runFrom (tm.initCfg w) u).state = none := by
    obtain ⟨u, _, hu⟩ := ht; exact ⟨u, hu⟩
  set u0 := Nat.find hex with hu0d
  have hu0 : (tm.runFrom (tm.initCfg w) u0).state = none := Nat.find_spec hex
  have hlive : ∀ u < u0, (tm.runFrom (tm.initCfg w) u).state ≠ none := fun u hu => Nat.find_min hex hu
  have hu0U : u0 ≤ U := by
    obtain ⟨u, hu1, hu2⟩ := ht; exact le_trans (Nat.find_min' hex hu2) hu1
  have hout : (tm.runFrom (tm.initCfg w) u0).output = encList encIntBin out := by
    obtain ⟨u, hu1, hu2⟩ := hcomp
    rw [← hu2, MultiTapeTM.runFrom_eq_of_halt tm _ (Nat.find_min' hex hu1) hu0]
  have hlenout : (encList encIntBin out).length ≤ U := by
    rw [← hout]; exact le_trans (runFrom_bounds tm w u0).2 hu0U
  have H1 := initSt_sht (W := W) k c d (qc e (some tm.q₀)) n IW (fun σ => WS0 IW w σ ∧ R σ)
    (by omega) (by
      have h1 : (2 * k + 2) * (c * (n + 1) ^ d + 2) = 2 * (k * M) + 2 * M := by rw [hM, hU]; ring
      have h2 : 2 * (k * (c * (n + 1) ^ d + 2)) = 2 * (k * M) := by rw [hM, hU]
      have h3 : tailE k c d n IW = Z + 2 * (k * M) + U := rfl
      omega)
  have H2 := mainLoop_sht e tm w u0 hu0 hlive hL (by omega)
  have H3 := decSt_sht (W := W) out (Z + 2 * (k * M)) (by
    have h1 : Z + 2 * (k * M) + (encList encIntBin out).length ≤ E := by omega
    have h2 : 2 ^ (Z + 2 * (k * M) + (encList encIntBin out).length) ≤ 2 ^ E :=
      Nat.pow_le_pow_right (by norm_num) h1
    omega)
  refine ((H1.mono (fun σ h => ⟨h.1, h.2.1, h.2.2⟩)
    (fun σ h => init_linv e tm c d w IW u0 R hIW σ h) le_rfl).seq
    ((H2.mono (fun σ h => h) (fun σ h => ?_) le_rfl).seq H3)).mono (fun σ h => h) (fun σ h => h) ?_
  · obtain ⟨_, ho, _⟩ := h
    simp only [Nat.sub_zero, hout] at ho
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := ho
    exact ⟨o5, o6, fun j hj => o10 j hj, by omega⟩
  · unfold tailCost
    have : u0 * ((stepSt e tm).cost + (1 + 1) + 2) ≤ U * ((stepSt e tm).cost + (1 + 1) + 2) :=
      Nat.mul_le_mul_right _ hu0U
    have h2 : decCost (Z + 2 * (k * M) + (encList encIntBin out).length) out.length ≤ decCost E U := by
      have := length_le_encList out
      unfold decCost frameCost
      gcongr
      · omega
      · omega
    rw [← hU, ← hE]
    omega
end simtail
end TM2RAM


end DNAp6

section DNAp7
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM
theorem pre_vals : regOps proPre (fun _ => 0) 1 = 5 ∧ regOps proPre (fun _ => 0) 4 = 1 ∧
    regOps proPre (fun _ => 0) 5 = -1 ∧ regOps proPre (fun _ => 0) 2 = 64 ∧
    ∀ a, 16 ≤ a → regOps proPre (fun _ => 0) a = 0 := by
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_⟩
  all_goals try simp [regOps, proPre, proSegA, proSegB, proSegC, HT.regOp, Function.update_apply]
  have h0 : a ≠ 0 := by omega
  have h1 : a ≠ 1 := by omega
  have h2 : a ≠ 2 := by omega
  have h3 : a ≠ 3 := by omega
  have h4 : a ≠ 4 := by omega
  have h5 : a ≠ 5 := by omega
  simp [regOps, proPre, proSegA, proSegB, proSegC, HT.regOp, Function.update_apply, h0, h1, h2, h3,
    h4, h5]
theorem inputAt_nil {r : ℕ → ℤ} (h : InputAt [] r) : r = fun _ => 0 := by
  funext a
  obtain ⟨h0, _, h2⟩ := h
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using h0
  · exact h2 a (by simpa using ha)
theorem prologue_nil_ht (M W : ℕ) (hM : 128 ≤ M) (hW : growL proPre M < 2 ^ W) :
    HT W prologue (fun r => InputAt [] r ∧ AbsLe M r) (ProDone []) (proCost 0) := by
  obtain ⟨v1, v4, v5, v2, vz⟩ := pre_vals
  set R := regOps proPre (fun _ => 0) with hR
  have hpre : HT W (Code.ofList proPre) (fun r => InputAt [] r ∧ AbsLe M r) (fun r => r = R) 55 := by
    apply HT.of_forall
    rintro r0 ⟨hin, hab⟩
    have h0 := inputAt_nil hin
    subst h0
    have hb := HT.ops W proPre (fun _ => 0) (by simp [proPre, proSegA, proSegB, proSegC, HT.isDet, isBasic])
      (stepsOK_of_absLe W proPre M _ (by omega) (proPre_consts M (by omega)) hab hW)
    rwa [length_proPre] at hb
  have hloop := HT.loop (W := W) (x := 1) (y := 5) (body := Code.ofList proBody)
    (fun j r => j = 0 ∧ r = R) (Tb := 0)
    (fun r ⟨_, hr⟩ => by rw [hr, v1, v5]; omega)
    (fun k r ⟨hk, _⟩ => absurd hk (by omega))
    (fun k c m hm => absurd hm.1 (by omega)) 0
  have hpost : HT W (Code.ofList proPost) (fun r => 0 = 0 ∧ r = R) (ProDone []) 3 := by
    apply HT.of_forall
    rintro r0 ⟨_, rfl⟩
    have hb := HT.ops W proPost R (by simp [proPost, HT.isDet, isBasic]) ?_
    · refine hb.post ?_
      rintro r rfl
      refine ⟨?_, ?_, ?_, fun j hj => absurd hj (by simp), fun a ha => ?_⟩
      · simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, v4, v5]
        simp
      · simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, v2]
        rfl
      · simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, v2,
          v4, v5]
        rfl
      · simp only [List.length_nil, add_zero, inBase] at ha
        simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
        exact vz a (by omega)
    · simp only [proPost, stepsOK_cons, stepsOK_nil, and_true]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        exact StepsOK.val' W _ _ _ 64 (lt_of_le_of_lt (by omega) (lt_of_le_of_lt (le_growL _ _) hW))
          (by rw [v4, v5]; omega) (by rw [v4, v5]; omega) h
      · exact StepsOK.auto W _ _ (by simp)
      · intro h
        refine StepsOK.val' W _ _ _ 128 (lt_of_le_of_lt (by omega) (lt_of_le_of_lt (le_growL _ _) hW))
          ?_ ?_ h <;>
        simp (disch := omega) only [HT.regOp, upd_ne, upd_eq, v2, v4, v5] <;> omega
  exact ((hpre.seq ((hloop.pre (fun r hr => ⟨rfl, hr⟩)).seq hpost))).cost (by simp [proCost])
theorem bound_M' (x : List ℤ) : 32 * x.length + 128 ≤ 2 ^ (bitSize x + 8) := by
  have h1 := length_le_bitSize x
  have h2 : bitSize x < 2 ^ bitSize x := Nat.lt_two_pow_self
  rw [pow_add]; norm_num; omega
theorem prologue_any (I : List ℤ) (W : ℕ) (hM : growL proPre (2 ^ (bitSize I + 8)) < 2 ^ W) :
    HT W prologue (fun r => InputAt I r ∧ AbsLe (2 ^ (bitSize I + 8)) r) (ProDone I)
      (proCost I.length) := by
  rcases I with _ | ⟨z, I'⟩
  · exact prologue_nil_ht _ W (by have := bound_M' []; simp at this ⊢; omega) hM
  · exact prologue_ht _ _ W (by simp) (bound_M' _) hM
def xferB : List Instr := [.copy 16 10, .copy 17 11, .copy 18 12]
def mainCodeB (S : St) : Code := .seq prologue (.seq (Code.ofList xferB) (.seq S.code emit))
theorem main_ht' (S : St) (x : List ℤ) (W T : ℕ) (out : List ℤ)
    (hM : growL proPre (2 ^ (bitSize x + 8)) < 2 ^ W)
    (hS : SHT W S (PreE x (inBase x.length)) (PostB W out) T) :
    HT W (mainCodeB S) (fun r => InputAt x r ∧ AbsLe (2 ^ (bitSize x + 8)) r) (EmPost out)
      (proCost x.length + 3 + T + emCost out.length) := by
  have hp := prologue_any x W hM
  have hxf : HT W (Code.ofList xferB) (ProDone x) (PreE x (inBase x.length)) 3 := by
    apply HT.of_forall
    rintro r0 ⟨h10, h11, h12, hin, hz⟩
    have hb := HT.ops W xferB r0 (by simp [xferB, HT.isDet, isBasic])
      (by simp only [xferB, stepsOK_cons, stepsOK_nil, and_true]
          exact ⟨StepsOK.auto W _ _ (by simp), StepsOK.auto W _ _ (by simp),
            StepsOK.auto W _ _ (by simp)⟩)
    refine hb.post ?_
    rintro r rfl
    have hinB : inBase x.length = 16 * x.length + 64 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h10]
    · simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h11]
    · simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h12]
    · intro j hj
      simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
      exact hin j hj
    · intro a ha
      simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
      exact hz a ha
  have hmain : HT W S.code (PreE x (inBase x.length)) (fun r => ∃ σ', PostB W out σ' ∧ A16 σ' r) T := by
    apply HT.of_forall
    intro r0 hr0
    exact (hS r0 hr0).pre (fun r e j _ => by rw [e])
  have hem : HT W emit (fun r => ∃ σ', PostB W out σ' ∧ A16 σ' r) (EmPost out) (emCost out.length) := by
    refine (emit_ht out W).pre ?_
    rintro r ⟨σ', ⟨B, h19, hB, h16, hW, hBl, hbuf⟩, hA⟩
    refine ⟨B, by rw [← hA 19 (by omega), h19], hB, h16, hW, by rw [← hA B h16, hBl], fun i hi => ?_⟩
    rw [← hA (B + 1 + i) (by omega), hbuf i hi]
  exact (hp.seq (hxf.seq (hmain.seq hem))).cost (by omega)
theorem readBlock_of_emPost' (out : List ℤ) (r : ℕ → ℤ) (h : EmPost out r) :
    readBlock r 0 (r 0).toNat = out := by
  obtain ⟨h0, h1⟩ := h
  rw [h0]; simp only [Int.toNat_natCast, readBlock]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  rw [show 0 + 1 + i = i + 1 by omega, h1 i hi2, List.getD_eq_getElem _ _ hi2]
theorem run_of_SHT (S : St) (x : List ℤ) (W T : ℕ) (out : List ℤ) (c : ℕ → Bool) (B extra : ℕ)
    (q : Polynomial ℕ) (hM : growL proPre (2 ^ (bitSize x + 8)) < 2 ^ W)
    (hWq : W ≤ q.eval (bitSize x + extra))
    (hS : SHT W S (PreE x (inBase x.length)) (PostB W out) T)
    (hB : proCost x.length + 3 + T + emCost out.length ≤ B) :
    RunBounded ((mainCodeB S).compile 0) noOracle c x B q extra ∧
      outputAfter ((mainCodeB S).compile 0) noOracle c x B = out := by
  have hm := main_ht' S x W T out hM hS
  have hpre : InputAt x (initMS x).reg ∧ AbsLe (2 ^ (bitSize x + 8)) (initMS x).reg := by
    refine ⟨inputAt_init x, ?_⟩
    refine (absLe_of_allBnd (initMS_bnd x)).mono ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨m', e, hpost, hcost, _⟩ := hm c (initMS x) hpre
  have hσW : bitSize x ≤ W := by
    have h2 : 2 ^ (bitSize x + 8) ≤ growL proPre (2 ^ (bitSize x + 8)) := le_growL _ _
    have h3 : 2 ^ (bitSize x + 8) < 2 ^ W := lt_of_le_of_lt h2 hM
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
  have hc : m'.cost ≤ B := by
    have h0 : (initMS x).cost = 0 := rfl
    rw [h0] at hcost; omega
  obtain ⟨hrun, hout⟩ := exec_top e noOracle B q extra hσW hWq hc
  refine ⟨hrun, ?_⟩
  rw [hout]
  simp only [outputOf, MS.toSt]
  exact readBlock_of_emPost' _ _ hpost
end TM2RAM


end DNAp7

section DNAp8
namespace TM2RAM
def PB (f : ℕ → ℕ) : Prop := ∃ A D : ℕ, ∀ B, f B ≤ A * (B + 1) ^ D
namespace PB
theorem const (a : ℕ) : PB (fun _ => a) := ⟨a, 0, fun B => by simp⟩
theorem id : PB (fun B => B) := ⟨1, 1, fun B => by simp⟩
theorem mono {f g : ℕ → ℕ} (hg : PB g) (h : ∀ B, f B ≤ g B) : PB f := by
  obtain ⟨A, D, hA⟩ := hg; exact ⟨A, D, fun B => (h B).trans (hA B)⟩
theorem add {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun B => f B + g B) := by
  obtain ⟨A, D, hA⟩ := hf; obtain ⟨A', D', hA'⟩ := hg
  refine ⟨A + A', D + D', fun B => ?_⟩
  have h1 : (B + 1) ^ D ≤ (B + 1) ^ (D + D') := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (B + 1) ^ D' ≤ (B + 1) ^ (D + D') := Nat.pow_le_pow_right (by omega) (by omega)
  have := hA B; have := hA' B
  calc f B + g B ≤ A * (B + 1) ^ D + A' * (B + 1) ^ D' := by omega
    _ ≤ A * (B + 1) ^ (D + D') + A' * (B + 1) ^ (D + D') := by gcongr
    _ = (A + A') * (B + 1) ^ (D + D') := by ring
theorem mul {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun B => f B * g B) := by
  obtain ⟨A, D, hA⟩ := hf; obtain ⟨A', D', hA'⟩ := hg
  refine ⟨A * A', D + D', fun B => ?_⟩
  calc f B * g B ≤ (A * (B + 1) ^ D) * (A' * (B + 1) ^ D') := Nat.mul_le_mul (hA B) (hA' B)
    _ = A * A' * (B + 1) ^ (D + D') := by ring
theorem pow {f : ℕ → ℕ} (hf : PB f) (j : ℕ) : PB (fun B => f B ^ j) := by
  induction j with
  | zero => simpa using const 1
  | succ j ih => simpa [pow_succ] using mul ih hf
theorem sub {f : ℕ → ℕ} (hf : PB f) (a : ℕ) : PB (fun B => f B - a) := mono hf (fun B => by omega)
theorem poly {f : ℕ → ℕ} (hf : PB f) :
    ∃ A D : ℕ, ∀ B extra, f B ≤ (Polynomial.C A * (Polynomial.X + 1) ^ D).eval (B + extra) := by
  obtain ⟨A, D, hA⟩ := hf
  refine ⟨A, D, fun B extra => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  exact (hA B).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
end PB
theorem pow_add_lt {a b x y : ℕ} (ha : a < 2 ^ x) (hb : b < 2 ^ y) : a + b < 2 ^ (x + y + 1) := by
  have h1 : 2 ^ x ≤ 2 ^ (x + y) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ y ≤ 2 ^ (x + y) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]; omega
end TM2RAM


end DNAp8

section DNAp9
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def encFin : St := .asg vN (.sub (.sub (.v vP) (.v vIW)) (.c 1))
theorem length_encList_le (I : List ℤ) : (encList encIntBin I).length ≤ 3 * bitSize I := by
  induction I with
  | nil => simp
  | cons z I ih => rw [length_encList_cons]; simp only [bitSize, List.map_cons, List.sum_cons] at ih ⊢; omega
section det
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q)
noncomputable def detS (c d : ℕ) : St :=
  .seq (encSt false (2 * k + 102)) (.seq encFin (simTail e tm c d))
theorem detS_sht (c d : ℕ) (I out : List ℤ) (W : ℕ)
    (hcomp : tm.Computes (encList encIntBin I) (encList encIntBin out))
    (ht : ∃ u ≤ c * ((encList encIntBin I).length + 1) ^ d,
      (tm.runFrom (tm.initCfg (encList encIntBin I)) u).state = none)
    (hWe : inBase I.length + I.length + (2 * k + 102) + 8 + 2 * (encList encIntBin I).length +
      2 ^ (bitSize I + 1) < 2 ^ W)
    (hWt : 4 * 2 ^ tailE k c d (encList encIntBin I).length (inBase I.length + I.length + (2 * k + 102)) +
      4 * tailE k c d (encList encIntBin I).length (inBase I.length + I.length + (2 * k + 102)) + 64 +
      ((encList encIntBin I).length + 1) ^ d + c + m < 2 ^ W) :
    SHT W (detS e tm c d) (PreE I (inBase I.length)) (PostB W out)
      (encCost false (2 * k + 102) (bitSize I) I.length + (encFin.cost +
        tailCost e tm c d (encList encIntBin I).length (inBase I.length + I.length + (2 * k + 102)))) := by
  set w := encList encIntBin I with hw
  set IW := inBase I.length + I.length + (2 * k + 102) with hIW
  have hinB : inBase I.length = 16 * I.length + 64 := rfl
  have H1 := encSt_sht (W := W) false I (inBase I.length) (2 * k + 102) (by omega) hWe
  have H3 := simTail_sht (W := W) e tm c d w IW out (fun _ => True) (by omega) hcomp ht hWt
  have H2 : SHT W encFin (fun σ => ∃ σ0, PreE I (inBase I.length) σ0 ∧ EInv false IW I σ0 0 σ)
      (fun σ => σ vN = (w.length : ℤ) ∧ σ vIW = (IW : ℤ) ∧ WS0 IW w σ ∧ True) encFin.cost := by
    refine SHT.of_wp rfl (fun σ ⟨σ0, _, hE⟩ => ?_) le_rfl
    obtain ⟨m', hm', _, hWS, _⟩ := hE
    have htk : I.take m' = I := by rw [show m' = I.length by omega]; exact List.take_length
    rw [htk] at hWS
    simp only [WD, Bool.false_eq_true, if_false] at hWS
    obtain ⟨w1, w2, w3, w4, w5⟩ := hWS
    have hv : σ vP - σ vIW = (w.length : ℤ) + 1 := by rw [w1, w2]; push_cast; ring
    have h2 : 2 ^ (bitSize I + 1) ≥ 1 := Nat.one_le_two_pow
    simp only [encFin, wp, Ex.ok, Ex.eval, hv]
    refine ⟨by simp [vN], ⟨⟨by simp [vP], by simp [vIW], by omega⟩, by show 1 < 2 ^ W; omega, by omega⟩,
      ?_, ?_, ?_, trivial⟩
    · simp
    · rw [Function.update_of_ne (by simp [vN, vIW])]; exact w1
    · refine ⟨?_, wordAt_upd w4 _ _ (by simp [vN]; omega), fun a ha => ?_⟩
      · rw [Function.update_of_ne (by simp [vN]; omega)]; exact w3
      · rw [Function.update_of_ne (by simp [vN]; omega)]; exact w5 a ha
  exact H1.seq (H2.seq H3)
theorem tailE_mono {c d n n' IW IW' : ℕ} (h1 : n ≤ n') (h2 : IW ≤ IW') :
    tailE k c d n IW ≤ tailE k c d n' IW' := by
  unfold tailE; gcongr
theorem tailCost_mono {c d n n' IW IW' : ℕ} (h1 : n ≤ n') (h2 : IW ≤ IW') :
    tailCost e tm c d n IW ≤ tailCost e tm c d n' IW' := by
  have := tailE_mono (k := k) (c := c) (d := d) h1 h2
  unfold tailCost decCost frameCost; gcongr
end det
theorem encCost_mono {fr : Bool} {VB K K' L L' : ℕ} (h1 : K ≤ K') (h2 : L ≤ L') :
    encCost fr VB K L ≤ encCost fr VB K' L' := by
  unfold encCost encLoopCost intCost loopCost; gcongr
theorem emCost_le (n : ℕ) : emCost n ≤ 23 + 6 * n := by unfold emCost; omega
theorem proCost_le (n : ℕ) : proCost n ≤ 60 + 7 * n := by unfold proCost; omega
theorem eval_CX (A D x : ℕ) : (Polynomial.C A * (Polynomial.X + 1) ^ D).eval x = A * (x + 1) ^ D := by
  simp
theorem det_base (F : List ℤ → List ℤ)
    (hF : ComputableInPolyTime F (encList encIntBin) (encList encIntBin)) :
    ∃ (P : Program) (A D : ℕ), ∀ (I : List ℤ) (cs : ℕ → Bool) (B extra : ℕ),
      A * (bitSize I + 1) ^ D ≤ B →
      RunBounded P noOracle cs I B (Polynomial.C A * (Polynomial.X + 1) ^ D) extra ∧
        outputAfter P noOracle cs I B = F I := by
  obtain ⟨t, s, ht, -, k, Q, hQ, tm, htm⟩ := hF
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  set e := Finite.equivFin Q
  set m := Nat.card Q
  have hPB : PB (fun B => ((B + 8) * 2 ^ 55 + (20 * B + 66 + (2 * k + 102) +
      2 * (k * (c * (3 * B + 1) ^ d + 2)) + c * (3 * B + 1) ^ d) + 4 * B + (3 * B + 1) ^ d + c + m + 20) +
      (63 + 7 * B + (encCost false (2 * k + 102) B B + (encFin.cost +
        tailCost e tm c d (3 * B) (17 * B + 64 + (2 * k + 102)))) + 23 + 6 * (c * (3 * B + 1) ^ d))) := by
    simp only [encCost, encLoopCost, intCost, loopCost, tailCost, decCost, frameCost, tailE]
    repeat (first | (with_reducible exact PB.const _) | (with_reducible exact PB.id) |
      (with_reducible apply PB.add) | (with_reducible apply PB.mul) | (with_reducible apply PB.pow))
  obtain ⟨A, D, hAD⟩ := hPB.poly
  refine ⟨(mainCodeB (detS e tm c d)).compile 0, A, D, fun I cs B extra hB => ?_⟩
  set bs := bitSize I with hbs
  set w := encList encIntBin I with hw
  set n := w.length with hn
  set L := I.length with hLd
  have hL : L ≤ bs := length_le_bitSize I
  have hn3 : n ≤ 3 * bs := length_encList_le I
  have hinB : inBase L = 16 * L + 64 := rfl
  set W := (bs + 8) * 2 ^ 55 + (20 * bs + 66 + (2 * k + 102) +
      2 * (k * (c * (3 * bs + 1) ^ d + 2)) + c * (3 * bs + 1) ^ d) + 4 * bs + (3 * bs + 1) ^ d + c + m + 20
    with hWd
  have hA1 := hAD bs extra
  have hA0 := hAD bs 0
  rw [eval_CX] at hA1 hA0
  simp only [add_zero] at hA0
  have hcomp := (htm I).1
  have hrt := (htm I).2.1
  have hhalt := halted_of_runsInTime tm w hrt
  have htn := hcd n
  have ht' : ∃ u ≤ c * (n + 1) ^ d, (tm.runFrom (tm.initCfg w) u).state = none := ⟨t n, htn, hhalt⟩
  have hpow : (n + 1) ^ d ≤ (3 * bs + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  have hU : c * (n + 1) ^ d ≤ c * (3 * bs + 1) ^ d := Nat.mul_le_mul_left c hpow
  have hlenout : (encList encIntBin (F I)).length ≤ c * (n + 1) ^ d := by
    obtain ⟨u, _, hu⟩ := hcomp
    rw [← hu]
    rcases le_total u (t n) with h | h
    · exact le_trans (runFrom_bounds tm w u).2 (by omega)
    · rw [MultiTapeTM.runFrom_eq_of_halt tm _ h hhalt]
      exact le_trans (runFrom_bounds tm w (t n)).2 htn
  have hE : tailE k c d n (inBase L + L + (2 * k + 102)) ≤ 20 * bs + 66 + (2 * k + 102) +
      2 * (k * (c * (3 * bs + 1) ^ d + 2)) + c * (3 * bs + 1) ^ d := by
    unfold tailE
    have : k * (c * (n + 1) ^ d + 2) ≤ k * (c * (3 * bs + 1) ^ d + 2) := by gcongr
    omega
  have hWe : inBase L + L + (2 * k + 102) + 8 + 2 * n + 2 ^ (bs + 1) < 2 ^ W := by
    have a1 : inBase L + L + (2 * k + 102) + 8 + 2 * n < 2 ^ (inBase L + L + (2 * k + 102) + 8 + 2 * n) :=
      Nat.lt_two_pow_self
    have a2 : 2 ^ (bs + 1) < 2 ^ (bs + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have a3 := pow_add_lt a1 a2
    have a4 : 2 ^ (inBase L + L + (2 * k + 102) + 8 + 2 * n + (bs + 2) + 1) ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hWt : 4 * 2 ^ tailE k c d n (inBase L + L + (2 * k + 102)) +
      4 * tailE k c d n (inBase L + L + (2 * k + 102)) + 64 + (n + 1) ^ d + c + m < 2 ^ W := by
    set E := tailE k c d n (inBase L + L + (2 * k + 102))
    have b1 : E < 2 ^ E := Nat.lt_two_pow_self
    have b2 : 4 * 2 ^ E + 4 * E + 64 < 2 ^ (E + 7) := by
      have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
      rw [pow_add]; omega
    have b3 : (3 * bs + 1) ^ d + c + m < 2 ^ ((3 * bs + 1) ^ d + c + m) := Nat.lt_two_pow_self
    have b4 := pow_add_lt b2 b3
    have b5 : 2 ^ (E + 7 + ((3 * bs + 1) ^ d + c + m) + 1) ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hM : growL proPre (2 ^ (bs + 8)) < 2 ^ W := by
    have c1 := growL_le_pow proPre (2 ^ (bs + 8)) Nat.one_le_two_pow
    rw [length_proPre, ← pow_mul] at c1
    have hlt : (bs + 8) * 2 ^ 55 < W := by rw [hWd]; omega
    have c2 : 2 ^ ((bs + 8) * 2 ^ 55) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) hlt
    omega
  have hS := detS_sht e tm c d I (F I) W hcomp ht' hWe hWt
  have hWq : W ≤ (Polynomial.C (A : ℕ) * (Polynomial.X + 1) ^ D).eval (bs + extra) := by
    rw [eval_CX]; exact le_trans (Nat.le_add_right W _) hA1
  refine run_of_SHT _ I W _ (F I) cs B extra _ hM hWq hS ?_
  have d1 := encCost_mono (fr := false) (VB := 2 * k + 102) (le_refl bs) hL
  have d2 := tailCost_mono e tm (c := c) (d := d) hn3
    (show inBase L + L + (2 * k + 102) ≤ 17 * bs + 64 + (2 * k + 102) by omega)
  have d3 := emCost_le (F I).length
  have d4 := proCost_le L
  have d5 := length_le_encList (F I)
  show proCost L + 3 + (encCost false (2 * k + 102) bs L + (encFin.cost +
    tailCost e tm c d n (inBase L + L + (2 * k + 102)))) + emCost (F I).length ≤ B
  omega
end TM2RAM


end DNAp9

section DNAp10
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
theorem det_bridge {α : Type} (enc : α → List ℤ) (size : α → ℕ) (Dom : α → Prop)
    (G : List ℤ → List ℤ) (hG : ComputableInPolyTime G (encList encIntBin) (encList encIntBin))
    (c d : ℕ) (hsz : ∀ a, CongruencyTU.bitSize (enc a) ≤ c * (size a + 1) ^ d) :
    CongruencyTU.DetSolves enc size Dom (fun a out => out = G (enc a)) := by
  obtain ⟨P, A, D, h⟩ := det_base G hG
  refine ⟨P, Polynomial.C A * (Polynomial.C c * (Polynomial.X + 1) ^ d + 1) ^ D,
    Polynomial.C A * (Polynomial.X + 1) ^ D, fun a _ => ?_⟩
  have hev : (Polynomial.C A * (Polynomial.C c * (Polynomial.X + 1) ^ d + 1) ^ D).eval (size a) =
      A * (c * (size a + 1) ^ d + 1) ^ D := by simp
  have hle : A * (bitSize (enc a) + 1) ^ D ≤
      (Polynomial.C A * (Polynomial.C c * (Polynomial.X + 1) ^ d + 1) ^ D).eval (size a) := by
    rw [hev]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hsz a; omega) _)
  obtain ⟨h1, h2⟩ := h (enc a) noCoins _ (size a) hle
  exact ⟨h1, h2⟩
end TM2RAM


end DNAp10

section DNAp11
namespace RecGaussColoring.Main.DNR
abbrev Ctx := (ℕ × List Bool) × (ℕ × ℕ)
abbrev RT := ℕ × (List ℤ × (List Bool × List Bool))
abbrev RS := ℕ × (List ℤ × ((List Bool × List Bool) × ℚ))
section api
variable (c : Ctx)
def adjL (u v : ℕ) : Bool := c.1.2.getD (u * c.1.1 + v) false
def memL (X : List Bool) (v : ℕ) : Bool := X.getD v false
def ofPred (p : ℕ → Bool) : List Bool := (List.range c.1.1).map p
def cardL (X : List Bool) : ℕ := ((List.range c.1.1).filter fun i => memL X i).length
def univL : List Bool := ofPred c fun _ => true
def emptyL : List Bool := ofPred c fun _ => false
def singleL (v : ℕ) : List Bool := ofPred c fun i => i == v
def interL (X Y : List Bool) : List Bool := ofPred c fun i => memL X i && memL Y i
def unionL (X Y : List Bool) : List Bool := ofPred c fun i => memL X i || memL Y i
def diffL (X Y : List Bool) : List Bool := ofPred c fun i => memL X i && !memL Y i
def insertL (v : ℕ) (X : List Bool) : List Bool := ofPred c fun i => i == v || memL X i
def subsetL (X Y : List Bool) : Bool := (List.range c.1.1).all fun i => !memL X i || memL Y i
def nonemptyL (X : List Bool) : Bool := (List.range c.1.1).any fun i => memL X i
def filterL (X : List Bool) (p : ℕ → Bool) : List Bool := ofPred c fun i => memL X i && p i
def nbInL (Y : List Bool) (v : ℕ) : List Bool := ofPred c fun y => memL Y y && adjL c v y
def nbL (v : ℕ) : List Bool := nbInL c (univL c) v
def nbSetInL (Y X : List Bool) : List Bool :=
  ofPred c fun y => memL Y y && (List.range c.1.1).any fun x => memL X x && adjL c x y
def degL (Y : List Bool) (v : ℕ) : ℕ := cardL c (nbInL c Y v)
def edgeCountL (S T : List Bool) : ℕ :=
  ((List.range c.1.1).map fun t => if memL T t then degL c S t else 0).sum
def encSetL (X : List Bool) : List ℤ := (List.range c.1.1).map fun i => if memL X i then 1 else 0
def firstInL (p : ℕ → Bool) : Option ℕ := (List.range c.1.1).find? p
def independentL (X : List Bool) : Bool :=
  (List.range c.1.1).all fun i => (List.range c.1.1).all fun j =>
    !(memL X i && memL X j && adjL c i j)
def neighborsL (X : List Bool) : List Bool :=
  ofPred c fun j => (List.range c.1.1).any fun i => memL X i && adjL c i j
def minL (X : List Bool) : ℕ := (firstInL c (memL X)).getD 0
end api
def irootL (x Q : ℕ) : ℕ := (List.range (x + 1)).foldl (fun b r => if r ^ Q ≤ x then r else b) 0
section bfs
variable (c : Ctx)
def bfsStepL (W : List Bool) (p : List Bool × List Bool) : List Bool × List Bool :=
  (diffL c (nbSetInL c W p.1) p.2, unionL c p.2 (diffL c (nbSetInL c W p.1) p.2))
def bfsL (W : List Bool) (v i : ℕ) : List Bool × List Bool :=
  (bfsStepL c W)^[i] (singleL c v, singleL c v)
def layerL (W : List Bool) (v i : ℕ) : List Bool := (bfsL c W v i).1
def ballL (W : List Bool) (v i : ℕ) : List Bool := (bfsL c W v i).2
def evenLayersL (W : List Bool) (v : ℕ) : List Bool :=
  ofPred c fun x => (List.range (c.1.1 + 1)).any fun i => i % 2 == 0 && memL (layerL c W v i) x
def twoColorAuxL : ℕ → List Bool → List Bool → List Bool
  | 0, _, A => A
  | f + 1, R, A =>
    if nonemptyL c R then
      twoColorAuxL f (diffL c R (ballL c R (minL c R) c.1.1)) (unionL c A (evenLayersL c R (minL c R)))
    else A
def twoColorSetL (W : List Bool) : List Bool :=
  interL c (twoColorAuxL c (cardL c W + 1) W (emptyL c)) W
def twoColorSideL (W : List Bool) : Option (List Bool) :=
  if independentL c (twoColorSetL c W) && independentL c (diffL c W (twoColorSetL c W)) then
    some (twoColorSetL c W) else none
end bfs
section mc
variable (c : Ctx)
def bigSideL (N S : List Bool) : List Bool :=
  if cardL c (diffL c N S) ≤ cardL c S then S else diffL c N S
def mcTestL (X : List Bool) : ℕ × List ℤ :=
  if !independentL c X then (1, [])
  else if nonemptyL c X && decide (cardL c (neighborsL c X) ≤ c.2.1 * cardL c X) then
    (0, 2 :: encSetL c X)
  else
    match twoColorSideL c (neighborsL c X) with
    | none => (1, [])
    | some S =>
      if c.1.1 ≤ c.2.1 * cardL c (bigSideL c (neighborsL c X) S) then
        (0, 1 :: encSetL c (bigSideL c (neighborsL c X) S))
      else (2, [])
def cpPairL (u v : ℕ) : Option (List ℤ) :=
  if u < v ∧ c.2.2 ≤ cardL c (interL c (nbL c u) (nbL c v)) then
    match (mcTestL c (interL c (nbL c u) (nbL c v))).1 with
    | 0 => some (mcTestL c (interL c (nbL c u) (nbL c v))).2
    | 1 => some [3, (u : ℤ), (v : ℤ)]
    | _ => none
  else none
def commonPhaseL : Option (List ℤ) :=
  (List.range c.1.1).findSome? fun u => (List.range c.1.1).findSome? fun v => cpPairL c u v
end mc
section coc
variable (c : Ctx)
def cocStepL (r0 : ℕ) (S T X Y : List Bool) : RT :=
  if subsetL c S X then (1, [], [], [])
  else
    match firstInL c (fun s => memL S s && !memL X s && decide (c.2.2 ≤ degL c Y s)) with
    | some s =>
      match (mcTestL c (nbInL c Y s)).1 with
      | 0 => (0, (mcTestL c (nbInL c Y s)).2, [], [])
      | 1 => (4, [], insertL c s X, unionL c Y (nbInL c T s))
      | _ => (3, [], [], [])
    | none =>
      match firstInL c (fun t => memL T t && !memL Y t &&
          decide (c.2.2 ≤ cardL c (nbSetInL c Y (nbInL c (nbL c r0) t)))) with
      | some t =>
        match (mcTestL c (nbSetInL c Y (nbInL c (nbL c r0) t))).1 with
        | 0 => (0, (mcTestL c (nbSetInL c Y (nbInL c (nbL c r0) t))).2, [], [])
        | 1 => (4, [], X, insertL c t Y)
        | _ => (3, [], [], [])
      | none => (2, [], X, Y)
def cocIterL (r0 : ℕ) (S T : List Bool) (st : RT) : RT :=
  if st.1 = 4 then cocStepL c r0 S T st.2.2.1 st.2.2.2 else st
def cocLoopL (r0 : ℕ) (S T : List Bool) (f : ℕ) (X Y : List Bool) : RT :=
  if ((cocIterL c r0 S T)^[f] (4, [], X, Y)).1 = 4 then (3, [], [], [])
  else (cocIterL c r0 S T)^[f] (4, [], X, Y)
def cutOrColorL (r0 : ℕ) (S T : List Bool) (t : ℕ) : RT :=
  cocLoopL c r0 S T (2 * c.1.1 + 2) (nbInL c S t) (nbSetInL c T (nbInL c S t))
end coc
section inner
variable (c : Ctx)
def scanUL (r0 : ℕ) (S T : List Bool) : List ℕ → Option RT
  | [] => none
  | t :: ts => if (cutOrColorL c r0 S T t).1 = 1 then scanUL r0 S T ts else some (cutOrColorL c r0 S T t)
def monoPairL (S : List Bool) : List ℤ :=
  match (List.range c.1.1).filter (fun x => memL S x) with
  | u :: v :: _ => [3, (u : ℤ), (v : ℤ)]
  | _ => [0]
def highDegL (δ : ℚ) (S T : List Bool) : List Bool :=
  filterL c T fun v => decide (δ / 4 ≤ (degL c S v : ℚ))
def innerStepL (r0 : ℕ) (δ : ℚ) (S T : List Bool) : RT :=
  if cardL c S ≤ 1 then (2, [], [], [])
  else if cardL c (highDegL c δ S T) < c.2.2 then (2, [], [], [])
  else
    match (mcTestL c (highDegL c δ S T)).1 with
    | 0 => (0, (mcTestL c (highDegL c δ S T)).2, [], [])
    | 1 =>
      match scanUL c r0 S T ((List.range c.1.1).filter fun x => memL (highDegL c δ S T) x) with
      | none => if subsetL c S (nbL c r0) then (0, monoPairL c S, [], []) else (2, [], [], [])
      | some r =>
        if r.1 = 0 then (0, r.2.1, [], [])
        else if r.1 = 2 then
          (if (edgeCountL c r.2.2.1 r.2.2.2 : ℚ) < δ * (cardL c r.2.2.2 : ℚ) / 2 then
            (1, [], r.2.2.1, r.2.2.2) else (3, [], r.2.2.1, r.2.2.2))
        else (2, [], [], [])
    | _ => (2, [], [], [])
def innerIterL (r0 : ℕ) (δ : ℚ) (st : RT) : RT :=
  if st.1 = 3 then innerStepL c r0 δ st.2.2.1 st.2.2.2 else st
def innerLoopL (r0 : ℕ) (δ : ℚ) (f : ℕ) (S T : List Bool) : RT :=
  if ((innerIterL c r0 δ)^[f] (3, [], S, T)).1 = 3 then (2, [], [], [])
  else (innerIterL c r0 δ)^[f] (3, [], S, T)
end inner
section reg
variable (c : Ctx)
def sideCutL (Sj Tj X Y : List Bool) (u : ℕ) : List Bool × List Bool :=
  (diffL c (nbInL c Sj u) X, diffL c (nbSetInL c Tj (diffL c (nbInL c Sj u) X)) Y)
def roundCutL (δ : ℚ) (Sj Tj X Y : List Bool) : List Bool × List Bool :=
  ((List.range c.1.1).filter fun u =>
      memL Y u && decide (δ / 3 ≤ ((cardL c (diffL c (nbInL c Sj u) X) : ℕ) : ℚ))).foldl
    (fun best u => if cardL c (sideCutL c Sj Tj X Y u).2 < cardL c best.2 then sideCutL c Sj Tj X Y u
      else best) (X, Y)
def bucketLoL (ℓ : ℕ) : ℚ := (4 / 3 : ℚ) ^ ℓ
def bucketL (S T : List Bool) (ℓ : ℕ) : List Bool :=
  filterL c T fun v => decide (bucketLoL ℓ ≤ (degL c S v : ℚ)) && decide ((degL c S v : ℚ) < bucketLoL (ℓ + 1))
def avgDegL (S T : List Bool) : ℚ := (edgeCountL c S T : ℚ) / (cardL c T : ℚ)
def regListL (S T : List Bool) : List ℕ :=
  (List.range (4 * c.1.1 + 4)).filter fun ℓ => decide (avgDegL c S T / 2 ≤ bucketLoL ℓ)
def regBucketL (S T : List Bool) : ℕ :=
  (regListL c S T).foldl
    (fun b ℓ => if edgeCountL c S (bucketL c S T b) < edgeCountL c S (bucketL c S T ℓ) then ℓ else b)
    ((regListL c S T).headD 0)
def peelStepL (Δr δr : ℚ) (p : List Bool × List Bool) : List Bool × List Bool :=
  (filterL c p.1 fun s => decide (Δr < (degL c p.2 s : ℚ)),
   filterL c p.2 fun w => decide (δr < (degL c p.1 w : ℚ)))
def regDeltaL (S T : List Bool) : ℚ :=
  (edgeCountL c (bucketL c S T (regBucketL c S T)) S : ℚ) / (4 * (cardL c S : ℚ))
def regPeelL (S T : List Bool) : List Bool × List Bool :=
  (peelStepL c (regDeltaL c S T) (bucketLoL (regBucketL c S T) / 4))^[2 * c.1.1 + 2]
    (S, bucketL c S T (regBucketL c S T))
def regularizeL (S T : List Bool) : (List Bool × List Bool) × ℚ :=
  (regPeelL c S T, bucketLoL (regBucketL c S T) / 4)
def roundStepL (r0 : ℕ) (S T : List Bool) (δ : ℚ) : RS :=
  if (innerLoopL c r0 δ (c.1.1 + 1) S T).1 = 0 then (0, (innerLoopL c r0 δ (c.1.1 + 1) S T).2.1, ([], []), 0)
  else if (innerLoopL c r0 δ (c.1.1 + 1) S T).1 = 1 then
    (1, [], regularizeL c (roundCutL c δ S T (innerLoopL c r0 δ (c.1.1 + 1) S T).2.2.1
        (innerLoopL c r0 δ (c.1.1 + 1) S T).2.2.2).1
      (roundCutL c δ S T (innerLoopL c r0 δ (c.1.1 + 1) S T).2.2.1
        (innerLoopL c r0 δ (c.1.1 + 1) S T).2.2.2).2)
  else (2, [], ([], []), 0)
def roundsL (r0 : ℕ) : ℕ → List Bool → List Bool → ℚ → Option (List ℤ)
  | 0, _, _, _ => none
  | R + 1, S, T, δ =>
    if (roundStepL c r0 S T δ).1 = 0 then some (roundStepL c r0 S T δ).2.1
    else if (roundStepL c r0 S T δ).1 = 1 then
      roundsL r0 R (roundStepL c r0 S T δ).2.2.1.1 (roundStepL c r0 S T δ).2.2.1.2
        (roundStepL c r0 S T δ).2.2.2
    else none
end reg
section approx
variable (c : Ctx)
def parentOfL (W : List Bool) (v i x : ℕ) : ℕ :=
  (firstInL c (fun y => memL (layerL c W v i) y && adjL c x y)).getD x
def ancL (W : List Bool) (v i x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => parentOfL c W v (i - (k + 1)) (ancL W v i x k)
def intraEdgeL (W : List Bool) (v l : ℕ) : Option (ℕ × ℕ × ℕ) :=
  (List.range (l + 1)).findSome? fun i => (List.range c.1.1).findSome? fun a =>
    (List.range c.1.1).findSome? fun b =>
      if memL (layerL c W v i) a && memL (layerL c W v i) b && adjL c a b then some (i, a, b) else none
def meetL (W : List Bool) (v i a b : ℕ) : ℕ :=
  (List.range (i + 1)).foldl
    (fun r h => if ancL c W v i a (i - h) = ancL c W v i b (i - h) then h else r) 0
def oddCycleL (W : List Bool) (v i a b : ℕ) : List Bool :=
  ofPred c fun x => (List.range (i - meetL c W v i a b + 1)).any fun k =>
    ancL c W v i a k == x || ancL c W v i b k == x
def altLayersL (W : List Bool) (v i : ℕ) : List Bool :=
  ofPred c fun x => (List.range (i + 1)).any fun j => j % 2 == i % 2 && memL (layerL c W v j) x
def bestLayerL (W : List Bool) (v l : ℕ) : ℕ :=
  (List.range (l + 1)).foldl (fun b i =>
    if cardL c (nbSetInL c W (altLayersL c W v i)) * cardL c (altLayersL c W v b) <
        cardL c (nbSetInL c W (altLayersL c W v b)) * cardL c (altLayersL c W v i) then i else b) 0
def isStepL (l : ℕ) (p : List Bool × List Bool × List Bool) : List Bool × List Bool × List Bool :=
  if nonemptyL c p.1 then
    match intraEdgeL c p.1 (minL c p.1) l with
    | some e => (diffL c p.1 (oddCycleL c p.1 (minL c p.1) e.1 e.2.1 e.2.2), p.2.1,
        unionL c p.2.2 (oddCycleL c p.1 (minL c p.1) e.1 e.2.1 e.2.2))
    | none =>
      (diffL c p.1 (unionL c (altLayersL c p.1 (minL c p.1) (bestLayerL c p.1 (minL c p.1) l))
          (nbSetInL c p.1 (altLayersL c p.1 (minL c p.1) (bestLayerL c p.1 (minL c p.1) l)))),
        unionL c p.2.1 (altLayersL c p.1 (minL c p.1) (bestLayerL c p.1 (minL c p.1) l)), p.2.2)
  else p
def approxISL (l : ℕ) (T : List Bool) : List Bool :=
  ((isStepL c l)^[cardL c T + 1] (T, emptyL c, emptyL c)).2.1
end approx
section top
variable (c : Ctx)
def binLoL (m i : ℕ) : ℚ := (1 + 1 / (m : ℚ)) ^ i
def inBinL (m i d : ℕ) : Bool := decide (binLoL m i ≤ (d : ℚ)) && decide ((d : ℚ) < binLoL m (i + 1))
def tripleSetsL (m v i j : ℕ) : List Bool × List Bool :=
  (filterL c (nbL c v) fun w => inBinL m j (degL c (univL c) w),
   filterL c (univL c) fun w => inBinL m i (degL c (filterL c (nbL c v) fun w => inBinL m j (degL c (univL c) w)) w))
def tripleListL (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range c.1.1).flatMap fun v => (List.range (m * (c.1.1 + 1) + 1)).flatMap fun i =>
    (List.range (m * (c.1.1 + 1) + 1)).map fun j => (v, i, j)
def tripleRunL (l m R v i j : ℕ) : Option (List ℤ) :=
  if independentL c (approxISL c l (tripleSetsL c m v i j).2) &&
      decide (c.1.1 ≤ c.2.1 * cardL c (approxISL c l (tripleSetsL c m v i j).2)) then
    some (1 :: encSetL c (approxISL c l (tripleSetsL c m v i j).2))
  else
    roundsL c v R
      (regularizeL c (tripleSetsL c m v i j).1 (tripleSetsL c m v i j).2).1.1
      (regularizeL c (tripleSetsL c m v i j).1 (tripleSetsL c m v i j).2).1.2
      (regularizeL c (tripleSetsL c m v i j).1 (tripleSetsL c m v i j).2).2
def algCtxL (l m R : ℕ) : List ℤ :=
  match commonPhaseL c with
  | some out => out
  | none =>
    match (tripleListL c m).findSome? (fun x => tripleRunL c l m R x.1 x.2.1 x.2.2) with
    | some out => out
    | none => [0]
end top
abbrev PrmT := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def mkCtx (p : PrmT) (n : ℕ) (A : List Bool) : Ctx :=
  ((n, A), (irootL (n ^ p.2.1) p.1, irootL (n ^ p.2.2.1) p.1))
def algL (p : PrmT) (n : ℕ) (A : List Bool) : List ℤ :=
  algCtxL (mkCtx p n A) p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
def parseN (h : ℤ) (t : List ℤ) : ℕ := ((List.range t.length).filter fun i => decide ((i : ℤ) < h)).length
def F (p : PrmT) : List ℤ → List ℤ
  | [] => [0]
  | h :: t =>
    if (parseN h t : ℤ) = h ∧ parseN h t * parseN h t = t.length then
      algL p (parseN h t) (t.map fun z => decide (z = 1))
    else [0]
end RecGaussColoring.Main.DNR


end DNAp11

section DNAp12
open scoped Classical
noncomputable section DNAnc12_0
namespace RecGaussColoring.Main.DNR
open RecGaussColoring.Main RecGaussColoring.Main.DN
def rep {n : ℕ} (X : Finset (Fin n)) : List Bool :=
  (List.range n).map fun i => if h : i < n then decide ((⟨i, h⟩ : Fin n) ∈ X) else false
def ctxOf (I : Graph3) (A : List Bool) (P : Prm) : Ctx := ((I.n, A), (P.kk I.n, P.psi I.n))
def AdjRep (I : Graph3) (A : List Bool) : Prop :=
  ∀ u v : Fin I.n, A.getD (u.val * I.n + v.val) false = true ↔ I.G.Adj u v
def prmT (P : Prm) : PrmT := (P.Q, P.aOut, P.aPsi, P.lIS, P.binM, P.rounds)
def encMC : MCRes → ℕ × List ℤ
  | MCRes.prog out => (0, out)
  | MCRes.multi => (1, [])
  | MCRes.unknown => (2, [])
def encCC (I : Graph3) : CCRes I → RT
  | CCRes.prog out => (0, out, [], [])
  | CCRes.mono => (1, [], [], [])
  | CCRes.cut X Y => (2, [], rep X, rep Y)
  | CCRes.fail => (3, [], [], [])
def encIn (I : Graph3) : InRes I → RT
  | InRes.prog out => (0, out, [], [])
  | InRes.cut X Y => (1, [], rep X, rep Y)
  | InRes.fail => (2, [], [], [])
variable (I : Graph3) (A : List Bool) (P : Prm)
end RecGaussColoring.Main.DNR

end DNAnc12_0
end DNAp12

section DNAp13
open scoped Classical
noncomputable section DNAnc13_0
namespace RecGaussColoring.Main.DNR
open RecGaussColoring.Main RecGaussColoring.Main.DN
variable (I : Graph3) (A : List Bool) (P : Prm)
theorem range_eq_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  rw [List.map_coe_finRange_eq_range]
theorem memL_rep {n : ℕ} (X : Finset (Fin n)) (v : Fin n) : memL (rep X) v.val = decide (v ∈ X) := by
  unfold memL rep
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.isLt]
  simp
theorem memL_rep_ge {n : ℕ} (X : Finset (Fin n)) (v : ℕ) (hv : n ≤ v) : memL (rep X) v = false := by
  unfold memL rep
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by simpa using hv)]
  simp
theorem memL_ofPred (p : ℕ → Bool) (i : ℕ) :
    memL (ofPred (ctxOf I A P) p) i = (decide (i < I.n) && p i) := by
  unfold memL ofPred ctxOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : i < I.n
  · rw [List.getElem?_range h]; simp [h]
  · rw [List.getElem?_eq_none (by simpa using h)]; simp [h]
theorem ofPred_rep (p : ℕ → Bool) (Z : Finset (Fin I.n)) (h : ∀ v : Fin I.n, p v.val = decide (v ∈ Z)) :
    ofPred (ctxOf I A P) p = rep Z := by
  unfold ofPred rep ctxOf
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [dif_pos hi]
  exact h ⟨i, hi⟩
theorem ofPred_eq (p : ℕ → Bool) :
    ofPred (ctxOf I A P) p = rep (Finset.univ.filter fun v : Fin I.n => p v.val = true) := by
  apply ofPred_rep
  intro v; simp
theorem cardL_eq (L : List Bool) :
    cardL (ctxOf I A P) L = (Finset.univ.filter fun v : Fin I.n => memL L v.val = true).card := by
  unfold cardL ctxOf
  simp only
  rw [range_eq_finRange, List.filter_map, List.length_map]
  have hnd : ((List.finRange I.n).filter ((fun i => memL L i) ∘ Fin.val)).Nodup :=
    (List.nodup_finRange I.n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v; simp
theorem cardL_rep (X : Finset (Fin I.n)) : cardL (ctxOf I A P) (rep X) = X.card := by
  rw [cardL_eq]
  congr 1
  ext v; simp [memL_rep]
theorem univL_eq : univL (ctxOf I A P) = rep (Finset.univ : Finset (Fin I.n)) := by
  unfold univL; apply ofPred_rep; intro v; simp
theorem emptyL_eq : emptyL (ctxOf I A P) = rep (∅ : Finset (Fin I.n)) := by
  unfold emptyL; apply ofPred_rep; intro v; simp
theorem singleL_eq (v : Fin I.n) : singleL (ctxOf I A P) v.val = rep ({v} : Finset (Fin I.n)) := by
  unfold singleL; apply ofPred_rep; intro w; rw [Bool.eq_iff_iff]; simp [Fin.ext_iff]
theorem interL_rep (X Y : Finset (Fin I.n)) :
    interL (ctxOf I A P) (rep X) (rep Y) = rep (X ∩ Y) := by
  unfold interL; apply ofPred_rep; intro w; simp [memL_rep]
theorem unionL_rep (X Y : Finset (Fin I.n)) :
    unionL (ctxOf I A P) (rep X) (rep Y) = rep (X ∪ Y) := by
  unfold unionL; apply ofPred_rep; intro w; simp [memL_rep]
theorem diffL_rep (X Y : Finset (Fin I.n)) :
    diffL (ctxOf I A P) (rep X) (rep Y) = rep (X \ Y) := by
  unfold diffL; apply ofPred_rep; intro w; simp [memL_rep]
theorem insertL_rep (v : Fin I.n) (X : Finset (Fin I.n)) :
    insertL (ctxOf I A P) v.val (rep X) = rep (insert v X) := by
  unfold insertL; apply ofPred_rep; intro w; rw [Bool.eq_iff_iff]; simp [memL_rep, Fin.ext_iff]
theorem subsetL_rep (X Y : Finset (Fin I.n)) :
    subsetL (ctxOf I A P) (rep X) (rep Y) = decide (X ⊆ Y) := by
  unfold subsetL ctxOf
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  simp only [List.mem_range]
  constructor
  · intro h v hv
    have := h v.val v.isLt
    simpa [memL_rep, hv] using this
  · intro h i hi
    have := @h ⟨i, hi⟩
    have e1 := memL_rep X ⟨i, hi⟩
    have e2 := memL_rep Y ⟨i, hi⟩
    simp only at e1 e2
    rw [e1, e2]
    by_cases hx : (⟨i, hi⟩ : Fin I.n) ∈ X <;> simp [hx, this]
theorem nonemptyL_rep (X : Finset (Fin I.n)) :
    nonemptyL (ctxOf I A P) (rep X) = decide X.Nonempty := by
  unfold nonemptyL ctxOf
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  simp only [List.mem_range]
  constructor
  · rintro ⟨i, hi, h⟩
    have e1 := memL_rep X ⟨i, hi⟩
    simp only at e1
    rw [e1] at h
    exact ⟨_, of_decide_eq_true h⟩
  · rintro ⟨v, hv⟩
    exact ⟨v.val, v.isLt, by rw [memL_rep]; simpa using hv⟩
theorem filterL_rep (X : Finset (Fin I.n)) (p : ℕ → Bool) :
    filterL (ctxOf I A P) (rep X) p = rep (X.filter fun v => p v.val = true) := by
  unfold filterL; apply ofPred_rep; intro w; simp [memL_rep]
theorem adjL_eq (hA : AdjRep I A) (u v : Fin I.n) :
    adjL (ctxOf I A P) u.val v.val = decide (I.G.Adj u v) := by
  unfold adjL ctxOf
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact hA u v
theorem nbInL_rep (hA : AdjRep I A) (Y : Finset (Fin I.n)) (v : Fin I.n) :
    nbInL (ctxOf I A P) (rep Y) v.val = rep (nbIn I Y v) := by
  unfold nbInL; apply ofPred_rep; intro w
  rw [memL_rep, adjL_eq I A P hA]
  simp [nbIn]
theorem nbL_rep (hA : AdjRep I A) (v : Fin I.n) : nbL (ctxOf I A P) v.val = rep (nb I v) := by
  unfold nbL; rw [univL_eq, nbInL_rep I A P hA]; rfl
theorem any_fin_iff (q : ℕ → Bool) :
    ((List.range I.n).any q = true) ↔ ∃ x : Fin I.n, q x.val = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨⟨i, List.mem_range.mp hi⟩, h⟩
  · rintro ⟨x, h⟩; exact ⟨x.val, List.mem_range.mpr x.isLt, h⟩
theorem all_fin_iff (q : ℕ → Bool) :
    ((List.range I.n).all q = true) ↔ ∀ x : Fin I.n, q x.val = true := by
  rw [List.all_eq_true]
  constructor
  · intro h x; exact h x.val (List.mem_range.mpr x.isLt)
  · intro h i hi; exact h ⟨i, List.mem_range.mp hi⟩
theorem nbSetInL_rep (hA : AdjRep I A) (Y X : Finset (Fin I.n)) :
    nbSetInL (ctxOf I A P) (rep Y) (rep X) = rep (nbSetIn I Y X) := by
  unfold nbSetInL; apply ofPred_rep; intro w
  rw [memL_rep]
  have : ((List.range (ctxOf I A P).1.1).any fun x => memL (rep X) x && adjL (ctxOf I A P) x w.val)
      = decide (∃ x ∈ X, I.G.Adj x w) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    change ((List.range I.n).any _ = true) ↔ _
    rw [any_fin_iff]
    simp only [memL_rep, adjL_eq I A P hA, Bool.and_eq_true, decide_eq_true_eq]
  rw [this]
  simp [nbSetIn]
theorem degL_rep (hA : AdjRep I A) (Y : Finset (Fin I.n)) (v : Fin I.n) :
    degL (ctxOf I A P) (rep Y) v.val = deg I Y v := by
  unfold degL; rw [nbInL_rep I A P hA, cardL_rep]; rfl
theorem edgeCountL_rep (hA : AdjRep I A) (S T : Finset (Fin I.n)) :
    edgeCountL (ctxOf I A P) (rep S) (rep T) = edgeCount I S T := by
  unfold edgeCountL edgeCount
  change ((List.range I.n).map _).sum = _
  rw [range_eq_finRange, List.map_map, ← Fin.sum_univ_def]
  simp only [Function.comp, memL_rep, degL_rep I A P hA, decide_eq_true_eq]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
theorem encSetL_rep (X : Finset (Fin I.n)) : encSetL (ctxOf I A P) (rep X) = encSet I X := by
  unfold encSetL encSet
  change (List.range I.n).map _ = _
  rw [range_eq_finRange, List.map_map]
  apply List.map_congr_left
  intro x _
  simp [memL_rep]
theorem firstInL_eq (p : ℕ → Bool) :
    firstInL (ctxOf I A P) p = (firstIn I (fun x => p x.val = true)).map Fin.val := by
  unfold firstInL firstIn
  change (List.range I.n).find? p = _
  rw [range_eq_finRange, List.find?_map]
  congr 2
  funext x; simp
theorem independentL_rep (hA : AdjRep I A) (X : Finset (Fin I.n)) :
    independentL (ctxOf I A P) (rep X) = decide (Independent I X) := by
  unfold independentL
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  change ((List.range I.n).all (fun i => (List.range I.n).all fun j =>
    !(memL (rep X) i && memL (rep X) j && adjL (ctxOf I A P) i j)) = true) ↔ _
  rw [all_fin_iff]
  simp only [all_fin_iff, memL_rep, adjL_eq I A P hA]
  unfold Independent
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · intro h i hi j hj hij
    rcases h i j with (h1 | h1) | h1
    · exact h1 hi
    · exact h1 hj
    · exact h1 hij
  · intro h i j
    by_cases hi : i ∈ X
    · by_cases hj : j ∈ X
      · exact Or.inr (h i hi j hj)
      · exact Or.inl (Or.inr hj)
    · exact Or.inl (Or.inl hi)
theorem neighborsL_rep (hA : AdjRep I A) (X : Finset (Fin I.n)) :
    neighborsL (ctxOf I A P) (rep X) = rep (neighbors I X) := by
  unfold neighborsL; apply ofPred_rep; intro w
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  change ((List.range I.n).any _ = true) ↔ _
  rw [any_fin_iff]
  simp only [memL_rep, adjL_eq I A P hA, Bool.and_eq_true, decide_eq_true_eq]
  simp [neighbors]
theorem find_finRange_min (X : Finset (Fin I.n)) (h : X.Nonempty) :
    (List.finRange I.n).find? (fun x => decide (x ∈ X)) = some (X.min' h) := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simpa using X.min'_mem h, (X.min' h).val, by simp, by simp, ?_⟩
  intro j hj
  simp only [List.getElem_finRange, Bool.not_eq_true', decide_eq_false_iff_not]
  intro hmem
  have := X.min'_le _ hmem
  rw [Fin.le_def] at this
  simp at this
  omega
theorem minL_rep (X : Finset (Fin I.n)) (h : X.Nonempty) :
    minL (ctxOf I A P) (rep X) = (X.min' h).val := by
  unfold minL
  rw [firstInL_eq]
  unfold firstIn
  simp only [memL_rep, decide_eq_true_eq]
  rw [find_finRange_min I X h]
  rfl
theorem irootL_eq (x Q : ℕ) : irootL x Q = iroot x Q := by
  unfold irootL iroot
  have key : ∀ k, (List.range (k + 1)).foldl (fun b r => if r ^ Q ≤ x then r else b) 0 =
      Nat.findGreatest (fun r => r ^ Q ≤ x) k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih, Nat.findGreatest_succ]
      simp
  exact key x
theorem bfsL_rep (hA : AdjRep I A) (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) :
    bfsL (ctxOf I A P) (rep W) v.val i = (rep (bfs I W v i).1, rep (bfs I W v i).2) := by
  induction i with
  | zero => simp [bfsL, bfs, singleL_eq]
  | succ i ih =>
    unfold bfsL bfs at *
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    unfold bfsStepL bfsStep
    rw [nbSetInL_rep I A P hA, diffL_rep, unionL_rep]
theorem layerL_rep (hA : AdjRep I A) (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) :
    layerL (ctxOf I A P) (rep W) v.val i = rep (layer I W v i) := by
  unfold layerL layer; rw [bfsL_rep I A P hA]
theorem ballL_rep (hA : AdjRep I A) (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) :
    ballL (ctxOf I A P) (rep W) v.val i = rep (ball I W v i) := by
  unfold ballL ball; rw [bfsL_rep I A P hA]
theorem evenLayersL_rep (hA : AdjRep I A) (W : Finset (Fin I.n)) (v : Fin I.n) :
    evenLayersL (ctxOf I A P) (rep W) v.val = rep (evenLayers I W v) := by
  unfold evenLayersL; apply ofPred_rep; intro x
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_eq_true]
  simp only [layerL_rep I A P hA, memL_rep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.mem_range]
  simp [evenLayers]
  constructor
  · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, ⟨hi, h1⟩, h2⟩
  · rintro ⟨i, ⟨hi, h1⟩, h2⟩; exact ⟨i, hi, h1, h2⟩
theorem twoColorAuxL_rep (hA : AdjRep I A) (f : ℕ) (R B : Finset (Fin I.n)) :
    twoColorAuxL (ctxOf I A P) f (rep R) (rep B) = rep (twoColorAux I f R B) := by
  induction f generalizing R B with
  | zero => rfl
  | succ f ih =>
    rw [twoColorAuxL, twoColorAux, nonemptyL_rep]
    by_cases h : R.Nonempty
    · rw [dif_pos h]
      simp only [h, decide_true, if_true]
      rw [minL_rep I A P R h]
      change twoColorAuxL (ctxOf I A P) f (diffL (ctxOf I A P) (rep R)
        (ballL (ctxOf I A P) (rep R) (R.min' h).val I.n))
        (unionL (ctxOf I A P) (rep B) (evenLayersL (ctxOf I A P) (rep R) (R.min' h).val)) = _
      rw [ballL_rep I A P hA, diffL_rep, evenLayersL_rep I A P hA, unionL_rep, ih]
    · rw [dif_neg h]
      simp [h]
theorem twoColorSetL_rep (hA : AdjRep I A) (W : Finset (Fin I.n)) :
    twoColorSetL (ctxOf I A P) (rep W) = rep (twoColorSet I W) := by
  unfold twoColorSetL twoColorSet
  rw [cardL_rep, emptyL_eq, twoColorAuxL_rep I A P hA, interL_rep]
theorem twoColorSideL_rep (hA : AdjRep I A) (W : Finset (Fin I.n)) :
    twoColorSideL (ctxOf I A P) (rep W) = (twoColorSide I W).map rep := by
  unfold twoColorSideL twoColorSide
  rw [twoColorSetL_rep I A P hA, diffL_rep, independentL_rep I A P hA,
    independentL_rep I A P hA]
  by_cases h : Independent I (twoColorSet I W) ∧ Independent I (W \ twoColorSet I W)
  · rw [if_pos h]; simp [h.1, h.2]
  · rw [if_neg h]
    have : ¬ (Independent I (twoColorSet I W) ∧ Independent I (W \ twoColorSet I W)) := h
    simp only [Option.map_none]
    rw [if_neg]
    simpa using this
theorem bigSideL_rep (N S : Finset (Fin I.n)) :
    bigSideL (ctxOf I A P) (rep N) (rep S) = rep (if (N \ S).card ≤ S.card then S else N \ S) := by
  unfold bigSideL
  rw [diffL_rep, cardL_rep, cardL_rep]
  split_ifs <;> rfl
theorem mcTest_mirror (hA : AdjRep I A) (X : Finset (Fin I.n)) :
    mcTestL (ctxOf I A P) (rep X) = encMC (mcTest I P X) := by
  unfold mcTestL mcTest
  rw [independentL_rep I A P hA, nonemptyL_rep, neighborsL_rep I A P hA, cardL_rep, cardL_rep,
    encSetL_rep, twoColorSideL_rep I A P hA]
  by_cases h1 : Independent I X
  · simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, if_false, not_true_eq_false]
    change (if (decide X.Nonempty && decide ((neighbors I X).card ≤ P.kk I.n * X.card)) = true then _
      else _) = _
    by_cases h2 : X.Nonempty ∧ (neighbors I X).card ≤ P.kk I.n * X.card
    · rw [if_pos (by simp [h2.1, h2.2]), if_pos h2]; rfl
    · rw [if_neg (by simpa using h2), if_neg h2]
      cases hS : twoColorSide I (neighbors I X) with
      | none => rfl
      | some S =>
        simp only [Option.map_some]
        rw [bigSideL_rep, encSetL_rep]
        change (if I.n ≤ P.kk I.n * cardL (ctxOf I A P)
            (rep (if (neighbors I X \ S).card ≤ S.card then S else neighbors I X \ S)) then _ else _) = _
        rw [cardL_rep]
        split_ifs <;> rfl
  · simp [h1, encMC]
theorem cpPairL_eq (hA : AdjRep I A) (u v : Fin I.n) :
    cpPairL (ctxOf I A P) u.val v.val =
      (if u < v ∧ P.psi I.n ≤ (nb I u ∩ nb I v).card then
        match mcTest I P (nb I u ∩ nb I v) with
        | MCRes.prog out => some out
        | MCRes.multi => some [3, (u.val : ℤ), (v.val : ℤ)]
        | MCRes.unknown => none
      else none) := by
  unfold cpPairL
  rw [nbL_rep I A P hA, nbL_rep I A P hA, interL_rep, cardL_rep, mcTest_mirror I A P hA]
  change (if u.val < v.val ∧ P.psi I.n ≤ (nb I u ∩ nb I v).card then _ else _) = _
  by_cases h : u < v ∧ P.psi I.n ≤ (nb I u ∩ nb I v).card
  · rw [if_pos (by exact ⟨Fin.lt_def.mp h.1, h.2⟩), if_pos h]
    cases mcTest I P (nb I u ∩ nb I v) <;> rfl
  · rw [if_neg (by rintro ⟨h1, h2⟩; exact h ⟨Fin.lt_def.mpr h1, h2⟩), if_neg h]
theorem commonPhase_mirror (hA : AdjRep I A) : commonPhaseL (ctxOf I A P) = commonPhase I P := by
  unfold commonPhaseL commonPhase
  change (List.range I.n).findSome? (fun u => (List.range I.n).findSome? fun v =>
    cpPairL (ctxOf I A P) u v) = _
  rw [range_eq_finRange, List.findSome?_map]
  congr 1
  funext u
  simp only [Function.comp]
  rw [List.findSome?_map]
  congr 1
  funext v
  simp only [Function.comp]
  rw [cpPairL_eq I A P hA]
  exact if_congr Iff.rfl rfl rfl
end RecGaussColoring.Main.DNR

end DNAnc13_0
end DNAp13

section DNAp14
open scoped Classical
noncomputable section DNAnc14_0
namespace RecGaussColoring.Main.DNR
open RecGaussColoring.Main RecGaussColoring.Main.DN
variable (I : Graph3) (A : List Bool) (P : Prm)
theorem ctxOf_n : (ctxOf I A P).1.1 = I.n := rfl
theorem ctxOf_psi : (ctxOf I A P).2.2 = P.psi I.n := rfl
def encCS : CCStep I → RT
  | CCStep.done r => encCC I r
  | CCStep.cont X Y => (4, [], rep X, rep Y)
def encIS : InStep I → RT
  | InStep.done r => encIn I r
  | InStep.cont X Y => (3, [], rep X, rep Y)
theorem encCC_tag (r : CCRes I) : (encCC I r).1 ≠ 4 := by
  cases r <;> simp [encCC]
theorem encIn_tag (r : InRes I) : (encIn I r).1 ≠ 3 := by
  cases r <;> simp [encIn]
theorem finRange_map_val' (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) (by simp)
theorem range_filter_rep (X : Finset (Fin I.n)) :
    (List.range I.n).filter (fun x => memL (rep X) x) =
      ((List.finRange I.n).filter (fun x => decide (x ∈ X))).map Fin.val := by
  rw [← finRange_map_val', List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp [memL_rep]
theorem firstInL_congr (p : ℕ → Bool) (q : Fin I.n → Prop)
    (h : ∀ x : Fin I.n, p x.val = true ↔ q x) :
    firstInL (ctxOf I A P) p = (firstIn I q).map Fin.val := by
  rw [firstInL_eq]
  have : (fun x : Fin I.n => p x.val = true) = q := funext fun x => propext (h x)
  rw [this]
theorem highDegL_rep (hA : AdjRep I A) (δ : ℚ) (S T : Finset (Fin I.n)) :
    highDegL (ctxOf I A P) δ (rep S) (rep T) = rep (highDeg I δ S T) := by
  unfold highDegL highDeg
  rw [filterL_rep]
  congr 1
  apply Finset.filter_congr
  intro v _
  simp [degL_rep I A P hA]
theorem cocStep_mirror (hA : AdjRep I A) (r0 : Fin I.n) (S T X Y : Finset (Fin I.n)) :
    cocStepL (ctxOf I A P) r0.val (rep S) (rep T) (rep X) (rep Y) =
      encCS I (cocStep I P r0 S T X Y) := by
  unfold cocStepL cocStep
  rw [subsetL_rep]
  by_cases hSX : S ⊆ X
  · simp [hSX, encCS, encCC]
  · simp only [hSX, decide_false, Bool.false_eq_true, if_false]
    rw [firstInL_congr I A P _ (fun s => s ∈ S ∧ s ∉ X ∧ P.psi I.n ≤ deg I Y s)
      (fun x => by simp [memL_rep, degL_rep I A P hA, ctxOf_psi, and_assoc])]
    rcases hs : firstIn I (fun s => s ∈ S ∧ s ∉ X ∧ P.psi I.n ≤ deg I Y s) with _ | s
    · simp only [Option.map_none]
      rw [firstInL_congr I A P _
        (fun t => t ∈ T ∧ t ∉ Y ∧ P.psi I.n ≤ (nbSetIn I Y (nbIn I (nb I r0) t)).card)
        (fun x => by
          simp [memL_rep, nbL_rep I A P hA, nbInL_rep I A P hA, nbSetInL_rep I A P hA,
            cardL_rep, ctxOf_psi, and_assoc])]
      rcases ht : firstIn I
          (fun t => t ∈ T ∧ t ∉ Y ∧ P.psi I.n ≤ (nbSetIn I Y (nbIn I (nb I r0) t)).card) with _ | t
      · simp [encCS, encCC]
      · simp only [Option.map_some]
        rw [nbL_rep I A P hA, nbInL_rep I A P hA, nbSetInL_rep I A P hA, mcTest_mirror I A P hA]
        rcases mcTest I P (nbSetIn I Y (nbIn I (nb I r0) t)) with out | _ | _ <;>
          simp [encMC, encCS, encCC, insertL_rep]
    · simp only [Option.map_some]
      rw [nbInL_rep I A P hA, mcTest_mirror I A P hA]
      rcases mcTest I P (nbIn I Y s) with out | _ | _ <;>
        simp [encMC, encCS, encCC, insertL_rep, unionL_rep, nbInL_rep I A P hA]
section loops
variable (c : Ctx)
theorem cocLoopL_succ_cont (r0 : ℕ) (S T : List Bool) (f : ℕ) (X Y X' Y' : List Bool)
    (h : cocStepL c r0 S T X Y = (4, [], X', Y')) :
    cocLoopL c r0 S T (f + 1) X Y = cocLoopL c r0 S T f X' Y' := by
  unfold cocLoopL
  rw [Function.iterate_succ_apply]
  have e : cocIterL c r0 S T (4, [], X, Y) = cocStepL c r0 S T X Y := by simp [cocIterL]
  rw [e, h]
theorem cocLoopL_succ_done (r0 : ℕ) (S T : List Bool) (f : ℕ) (X Y : List Bool)
    (h : (cocStepL c r0 S T X Y).1 ≠ 4) :
    cocLoopL c r0 S T (f + 1) X Y = cocStepL c r0 S T X Y := by
  unfold cocLoopL
  rw [Function.iterate_succ_apply]
  have e : cocIterL c r0 S T (4, [], X, Y) = cocStepL c r0 S T X Y := by simp [cocIterL]
  rw [e]
  have hfix : cocIterL c r0 S T (cocStepL c r0 S T X Y) = cocStepL c r0 S T X Y := by
    simp [cocIterL, h]
  rw [Function.iterate_fixed hfix, if_neg h]
theorem innerLoopL_succ_cont (r0 : ℕ) (δ : ℚ) (f : ℕ) (S T X Y : List Bool)
    (h : innerStepL c r0 δ S T = (3, [], X, Y)) :
    innerLoopL c r0 δ (f + 1) S T = innerLoopL c r0 δ f X Y := by
  unfold innerLoopL
  rw [Function.iterate_succ_apply]
  have e : innerIterL c r0 δ (3, [], S, T) = innerStepL c r0 δ S T := by simp [innerIterL]
  rw [e, h]
theorem innerLoopL_succ_done (r0 : ℕ) (δ : ℚ) (f : ℕ) (S T : List Bool)
    (h : (innerStepL c r0 δ S T).1 ≠ 3) :
    innerLoopL c r0 δ (f + 1) S T = innerStepL c r0 δ S T := by
  unfold innerLoopL
  rw [Function.iterate_succ_apply]
  have e : innerIterL c r0 δ (3, [], S, T) = innerStepL c r0 δ S T := by simp [innerIterL]
  rw [e]
  have hfix : innerIterL c r0 δ (innerStepL c r0 δ S T) = innerStepL c r0 δ S T := by
    simp [innerIterL, h]
  rw [Function.iterate_fixed hfix, if_neg h]
end loops
theorem cocLoop_mirror (hA : AdjRep I A) (r0 : Fin I.n) (S T : Finset (Fin I.n)) :
    ∀ (f : ℕ) (X Y : Finset (Fin I.n)),
      cocLoopL (ctxOf I A P) r0.val (rep S) (rep T) f (rep X) (rep Y) =
        encCC I (cocLoop I P r0 S T f X Y) := by
  intro f
  induction f with
  | zero => intro X Y; simp [cocLoopL, cocLoop, encCC]
  | succ f ih =>
    intro X Y
    have hm := cocStep_mirror I A P hA r0 S T X Y
    rcases hst : cocStep I P r0 S T X Y with r | ⟨X', Y'⟩
    · rw [hst] at hm
      simp only [encCS] at hm
      rw [cocLoopL_succ_done _ _ _ _ _ _ _ (by rw [hm]; exact encCC_tag I r), hm]
      simp [cocLoop, hst]
    · rw [hst] at hm
      simp only [encCS] at hm
      rw [cocLoopL_succ_cont _ _ _ _ _ _ _ _ _ hm, ih]
      simp [cocLoop, hst]
theorem cutOrColor_mirror (hA : AdjRep I A) (r0 : Fin I.n) (S T : Finset (Fin I.n)) (t : Fin I.n) :
    cutOrColorL (ctxOf I A P) r0.val (rep S) (rep T) t.val = encCC I (cutOrColor I P r0 S T t) := by
  unfold cutOrColorL cutOrColor
  rw [nbInL_rep I A P hA, nbSetInL_rep I A P hA, ctxOf_n]
  exact cocLoop_mirror I A P hA r0 S T _ _ _
theorem scanU_mirror (hA : AdjRep I A) (r0 : Fin I.n) (S T : Finset (Fin I.n)) :
    ∀ l : List (Fin I.n),
      scanUL (ctxOf I A P) r0.val (rep S) (rep T) (l.map Fin.val) =
        (scanU I P r0 S T l).map (encCC I) := by
  intro l
  induction l with
  | nil => simp [scanUL, scanU]
  | cons t ts ih =>
    simp only [List.map_cons, scanUL, scanU]
    rw [cutOrColor_mirror I A P hA]
    rcases cutOrColor I P r0 S T t with out | _ | ⟨X, Y⟩ | _
    · simp [encCC]
    · simpa [encCC] using ih
    · simp [encCC]
    · simp [encCC]
theorem monoPair_mirror (S : Finset (Fin I.n)) :
    monoPairL (ctxOf I A P) (rep S) = monoPair I S := by
  unfold monoPairL monoPair
  rw [ctxOf_n, range_filter_rep]
  rcases (List.finRange I.n).filter (fun x => decide (x ∈ S)) with _ | ⟨u, _ | ⟨v, rest⟩⟩ <;> simp
theorem innerStep_mirror (hA : AdjRep I A) (r0 : Fin I.n) (δ : ℚ) (S T : Finset (Fin I.n)) :
    innerStepL (ctxOf I A P) r0.val δ (rep S) (rep T) = encIS I (innerStep I P r0 δ S T) := by
  unfold innerStepL innerStep
  rw [highDegL_rep I A P hA, cardL_rep, cardL_rep, ctxOf_psi]
  by_cases h1 : S.card ≤ 1
  · simp [h1, encIS, encIn]
  · simp only [h1, if_false]
    by_cases h2 : (highDeg I δ S T).card < P.psi I.n
    · simp [h2, encIS, encIn]
    · simp only [h2, if_false]
      rw [mcTest_mirror I A P hA]
      rcases mcTest I P (highDeg I δ S T) with out | _ | _
      · simp [encMC, encIS, encIn]
      · simp only [encMC]
        rw [ctxOf_n, range_filter_rep, scanU_mirror I A P hA]
        rcases scanU I P r0 S T ((List.finRange I.n).filter fun x => decide (x ∈ highDeg I δ S T))
          with _ | r
        · simp only [Option.map_none]
          rw [nbL_rep I A P hA, subsetL_rep, monoPair_mirror]
          by_cases h3 : S ⊆ nb I r0 <;> simp [h3, encIS, encIn]
        · rcases r with out | _ | ⟨X, Y⟩ | _
          · simp [encCC, encIS, encIn]
          · simp [encCC, encIS, encIn]
          · simp only [Option.map_some, encCC]
            rw [edgeCountL_rep I A P hA, cardL_rep]
            by_cases h4 : (edgeCount I X Y : ℚ) < δ * (Y.card : ℚ) / 2 <;>
              simp [h4, encIS, encIn]
          · simp [encCC, encIS, encIn]
      · simp [encMC, encIS, encIn]
theorem innerLoop_mirror (hA : AdjRep I A) (r0 : Fin I.n) (δ : ℚ) (f : ℕ) (S T : Finset (Fin I.n)) :
    innerLoopL (ctxOf I A P) r0.val δ f (rep S) (rep T) = encIn I (innerLoop I P r0 δ f S T) := by
  induction f generalizing S T with
  | zero => simp [innerLoopL, innerLoop, encIn]
  | succ f ih =>
    have hm := innerStep_mirror I A P hA r0 δ S T
    rcases hst : innerStep I P r0 δ S T with r | ⟨X', Y'⟩
    · rw [hst] at hm
      simp only [encIS] at hm
      rw [innerLoopL_succ_done _ _ _ _ _ _ (by rw [hm]; exact encIn_tag I r), hm]
      simp [innerLoop, hst]
    · rw [hst] at hm
      simp only [encIS] at hm
      rw [innerLoopL_succ_cont _ _ _ _ _ _ _ _ hm, ih]
      simp [innerLoop, hst]
end RecGaussColoring.Main.DNR

end DNAnc14_0
end DNAp14

section DNAp15
open scoped Classical
noncomputable section DNAnc15_0
namespace RecGaussColoring.Main.DNR.D3
open RecGaussColoring.Main RecGaussColoring.Main.DN RecGaussColoring.Main.DNR
variable (I : Graph3) (A : List Bool) (P : Prm)
theorem range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  rw [List.map_coe_finRange_eq_range]
theorem n_eq : (ctxOf I A P).1.1 = I.n := rfl
theorem sideCutL_rep (hA : AdjRep I A) (Sj Tj X Y : Finset (Fin I.n)) (u : Fin I.n) :
    sideCutL (ctxOf I A P) (rep Sj) (rep Tj) (rep X) (rep Y) u.val =
      (rep (sideCut I Sj Tj X Y u).1, rep (sideCut I Sj Tj X Y u).2) := by
  unfold sideCutL sideCut
  rw [nbInL_rep I A P hA, diffL_rep, nbSetInL_rep I A P hA, diffL_rep]
theorem foldl_rel {α β γ : Type} (g : β → γ) (fL : γ → α → γ) (fD : β → α → β) (l : List α) (b : β)
    (h : ∀ b a, a ∈ l → fL (g b) a = g (fD b a)) : l.foldl fL (g b) = g (l.foldl fD b) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [h b a (by simp), ih]
    intro b' a' ha'; exact h b' a' (by simp [ha'])
theorem roundCutL_rep (hA : AdjRep I A) (δ : ℚ) (Sj Tj X Y : Finset (Fin I.n)) :
    roundCutL (ctxOf I A P) δ (rep Sj) (rep Tj) (rep X) (rep Y) =
      (rep (roundCut I δ Sj Tj X Y).1, rep (roundCut I δ Sj Tj X Y).2) := by
  unfold roundCutL roundCut
  rw [n_eq, range_eq, List.filter_map, List.foldl_map]
  have hfil : ((List.finRange I.n).filter ((fun u => memL (rep Y) u &&
        decide (δ / 3 ≤ ((cardL (ctxOf I A P) (diffL (ctxOf I A P) (nbInL (ctxOf I A P) (rep Sj) u) (rep X)) : ℕ) : ℚ)))
        ∘ Fin.val)) =
      (List.finRange I.n).filter (fun u => decide (u ∈ Y ∧ δ / 3 ≤ ((nbIn I Sj u \ X).card : ℚ))) := by
    apply List.filter_congr
    intro u _
    simp only [Function.comp, memL_rep, nbInL_rep I A P hA, diffL_rep, cardL_rep]
    by_cases h1 : u ∈ Y <;> simp [h1]
  rw [hfil]
  exact foldl_rel (fun p : Finset (Fin I.n) × Finset (Fin I.n) => (rep p.1, rep p.2)) _ _ _ (X, Y)
    (fun b u _ => by
      simp only [sideCutL_rep I A P hA, cardL_rep]
      split_ifs <;> rfl)
theorem bucketL_rep (hA : AdjRep I A) (S T : Finset (Fin I.n)) (ℓ : ℕ) :
    bucketL (ctxOf I A P) (rep S) (rep T) ℓ = rep (bucket I S T ℓ) := by
  unfold bucketL bucket
  rw [filterL_rep]
  congr 1
  apply Finset.filter_congr
  intro v _
  simp only [degL_rep I A P hA, bucketLoL, bucketLo, Bool.and_eq_true, decide_eq_true_eq]
theorem avgDegL_rep (hA : AdjRep I A) (S T : Finset (Fin I.n)) :
    avgDegL (ctxOf I A P) (rep S) (rep T) = avgDeg I S T := by
  unfold avgDegL avgDeg
  rw [edgeCountL_rep I A P hA, cardL_rep]
theorem regListL_rep (hA : AdjRep I A) (S T : Finset (Fin I.n)) :
    regListL (ctxOf I A P) (rep S) (rep T) =
      (List.range (4 * I.n + 4)).filter fun ℓ => decide (avgDeg I S T / 2 ≤ bucketLo ℓ) := by
  unfold regListL
  rw [avgDegL_rep I A P hA]
  rfl
theorem regBucketL_rep (hA : AdjRep I A) (S T : Finset (Fin I.n)) :
    regBucketL (ctxOf I A P) (rep S) (rep T) = regBucket I S T := by
  unfold regBucketL regBucket
  rw [regListL_rep I A P hA]
  simp only [bucketL_rep I A P hA, edgeCountL_rep I A P hA]
theorem peelStepL_rep (hA : AdjRep I A) (Δr δr : ℚ) (p : Finset (Fin I.n) × Finset (Fin I.n)) :
    peelStepL (ctxOf I A P) Δr δr (rep p.1, rep p.2) =
      (rep (peelStep I Δr δr p).1, rep (peelStep I Δr δr p).2) := by
  unfold peelStepL peelStep
  simp only [filterL_rep, degL_rep I A P hA, decide_eq_true_eq]
theorem peel_iter_rep (hA : AdjRep I A) (Δr δr : ℚ) (k : ℕ) (p : Finset (Fin I.n) × Finset (Fin I.n)) :
    (peelStepL (ctxOf I A P) Δr δr)^[k] (rep p.1, rep p.2) =
      (rep ((peelStep I Δr δr)^[k] p).1, rep ((peelStep I Δr δr)^[k] p).2) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, peelStepL_rep I A P hA]
    exact ih _
theorem regDeltaL_rep (hA : AdjRep I A) (S T : Finset (Fin I.n)) :
    regDeltaL (ctxOf I A P) (rep S) (rep T) =
      (edgeCount I (bucket I S T (regBucket I S T)) S : ℚ) / (4 * S.card) := by
  unfold regDeltaL
  rw [regBucketL_rep I A P hA, bucketL_rep I A P hA, edgeCountL_rep I A P hA, cardL_rep]
def encRS : RStep I → RS
  | RStep.prog out => (0, out, ([], []), 0)
  | RStep.next S T δ => (1, [], (rep S, rep T), δ)
  | RStep.fail => (2, [], ([], []), 0)
end RecGaussColoring.Main.DNR.D3
namespace RecGaussColoring.Main.DNR
open RecGaussColoring.Main RecGaussColoring.Main.DN RecGaussColoring.Main.DNR.D3
variable (I : Graph3) (A : List Bool) (P : Prm)
theorem regularize_mirror (hA : AdjRep I A) (S T : Finset (Fin I.n)) :
    regularizeL (ctxOf I A P) (rep S) (rep T) =
      ((rep (regularize I S T).1, rep (regularize I S T).2.1), (regularize I S T).2.2) := by
  unfold regularizeL regPeelL regularize
  rw [regDeltaL_rep I A P hA, regBucketL_rep I A P hA, bucketL_rep I A P hA, n_eq]
  have := peel_iter_rep I A P hA ((edgeCount I (bucket I S T (regBucket I S T)) S : ℚ) / (4 * S.card))
    (bucketLoL (regBucket I S T) / 4) (2 * I.n + 2) (S, bucket I S T (regBucket I S T))
  rw [this]
  rfl
namespace D3
theorem roundStepL_rep (hA : AdjRep I A) (r0 : Fin I.n) (S T : Finset (Fin I.n)) (δ : ℚ) :
    roundStepL (ctxOf I A P) r0.val (rep S) (rep T) δ = encRS I (roundStep I P r0 S T δ) := by
  unfold roundStepL roundStep
  rw [n_eq, innerLoop_mirror I A P hA]
  rcases innerLoop I P r0 δ (I.n + 1) S T with out | ⟨X, Y⟩ | _
  · rfl
  · simp only [encIn, encRS]
    rw [roundCutL_rep I A P hA, regularize_mirror I A P hA]
    simp
  · rfl
end D3
theorem rounds_mirror (hA : AdjRep I A) (r0 : Fin I.n) (R : ℕ) (S T : Finset (Fin I.n)) (δ : ℚ) :
    roundsL (ctxOf I A P) r0.val R (rep S) (rep T) δ = rounds I P r0 R S T δ := by
  induction R generalizing S T δ with
  | zero => rfl
  | succ R ih =>
    rw [roundsL, rounds, D3.roundStepL_rep I A P hA]
    rcases roundStep I P r0 S T δ with out | ⟨S', T', δ'⟩ | _
    · rfl
    · simp only [encRS]
      exact ih S' T' δ'
    · rfl
end RecGaussColoring.Main.DNR

end DNAnc15_0
end DNAp15

section DNAp16
open scoped Classical
noncomputable section DNAnc16_0
namespace RecGaussColoring.Main.DNR
open RecGaussColoring.Main RecGaussColoring.Main.DN
namespace DNR4
variable (I : Graph3) (A : List Bool) (P : Prm)
theorem findSome?_range {β : Type} (n : ℕ) (f : ℕ → Option β) :
    (List.range n).findSome? f = (List.finRange n).findSome? (fun x => f x.val) := by
  rw [← List.map_coe_finRange_eq_range, List.findSome?_map]; rfl
theorem foldl_findGreatest (p : ℕ → Prop) [DecidablePred p] (i : ℕ) :
    (List.range (i + 1)).foldl (fun r h => if p h then h else r) 0 = Nat.findGreatest p i := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih, Nat.findGreatest_succ]
    simp
theorem parentOfL_eq (hA : AdjRep I A) (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) (x : Fin I.n) :
    parentOfL (ctxOf I A P) (rep W) v.val i x.val = (parentOf I W v i x).val := by
  unfold parentOfL parentOf
  rw [firstInL_eq]
  simp only [layerL_rep I A P hA, memL_rep, adjL_eq I A P hA, Bool.and_eq_true, decide_eq_true_eq]
  cases firstIn I (fun y => y ∈ layer I W v i ∧ I.G.Adj x y) <;> rfl
theorem ancL_eq (hA : AdjRep I A) (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) (x : Fin I.n) (k : ℕ) :
    ancL (ctxOf I A P) (rep W) v.val i x.val k = (anc I W v i x k).val := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [ancL, anc, ih, parentOfL_eq I A P hA]
theorem intraEdgeL_eq (hA : AdjRep I A) (W : Finset (Fin I.n)) (v : Fin I.n) (l : ℕ) :
    intraEdgeL (ctxOf I A P) (rep W) v.val l =
      (intraEdge I W v l).map (fun e => (e.1, e.2.1.val, e.2.2.val)) := by
  unfold intraEdgeL intraEdge
  rw [List.map_findSome?]
  congr 1; funext i
  simp only [Function.comp]
  rw [show (ctxOf I A P).1.1 = I.n from rfl, findSome?_range, List.map_findSome?]
  congr 1; funext a
  simp only [Function.comp]
  rw [findSome?_range, List.map_findSome?]
  congr 1; funext b
  simp only [Function.comp, layerL_rep I A P hA, memL_rep, adjL_eq I A P hA]
  by_cases h1 : a ∈ layer I W v i <;> by_cases h2 : b ∈ layer I W v i <;>
    by_cases h3 : I.G.Adj a b <;> simp [h1, h2, h3]
theorem meetL_eq (hA : AdjRep I A) (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) (a b : Fin I.n) :
    meetL (ctxOf I A P) (rep W) v.val i a.val b.val =
      Nat.findGreatest (fun h => anc I W v i a (i - h) = anc I W v i b (i - h)) i := by
  unfold meetL
  simp only [ancL_eq I A P hA]
  rw [← foldl_findGreatest]
  congr 1; funext r h
  by_cases hh : anc I W v i a (i - h) = anc I W v i b (i - h)
  · simp [hh]
  · have : (anc I W v i a (i - h)).val ≠ (anc I W v i b (i - h)).val := fun e => hh (Fin.ext e)
    simp [hh, this]
theorem oddCycleL_eq (hA : AdjRep I A) (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) (a b : Fin I.n) :
    oddCycleL (ctxOf I A P) (rep W) v.val i a.val b.val = rep (oddCycle I W v i a b) := by
  unfold oddCycleL
  rw [ofPred_eq, meetL_eq I A P hA]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, ancL_eq I A P hA, Fin.val_inj, oddCycle, Finset.mem_union,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, h | h⟩
    · exact Or.inl ⟨k, hk, h⟩
    · exact Or.inr ⟨k, hk, h⟩
  · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
    · exact ⟨k, hk, Or.inl h⟩
    · exact ⟨k, hk, Or.inr h⟩
theorem altLayersL_eq (hA : AdjRep I A) (W : Finset (Fin I.n)) (v : Fin I.n) (i : ℕ) :
    altLayersL (ctxOf I A P) (rep W) v.val i = rep (altLayers I W v i) := by
  unfold altLayersL
  rw [ofPred_eq]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq, layerL_rep I A P hA, memL_rep, decide_eq_true_eq, altLayers,
    Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, h1, h2⟩; exact ⟨j, ⟨hj, h1⟩, h2⟩
  · rintro ⟨j, ⟨hj, h1⟩, h2⟩; exact ⟨j, hj, h1, h2⟩
theorem bestLayerL_eq (hA : AdjRep I A) (W : Finset (Fin I.n)) (v : Fin I.n) (l : ℕ) :
    bestLayerL (ctxOf I A P) (rep W) v.val l = bestLayer I W v l := by
  unfold bestLayerL bestLayer
  simp only [altLayersL_eq I A P hA, nbSetInL_rep I A P hA, cardL_rep]
def phi (p : Finset (Fin I.n) × Finset (Fin I.n) × Finset (Fin I.n)) :
    List Bool × List Bool × List Bool := (rep p.1, rep p.2.1, rep p.2.2)
theorem isStepL_eq (hA : AdjRep I A) (l : ℕ)
    (p : Finset (Fin I.n) × Finset (Fin I.n) × Finset (Fin I.n)) :
    isStepL (ctxOf I A P) l (phi I p) = phi I (isStep I l p) := by
  obtain ⟨V, B, D⟩ := p
  by_cases h : V.Nonempty
  · have hd : isStep I l (V, B, D) = match intraEdge I V (V.min' h) l with
        | some e => (V \ oddCycle I V (V.min' h) e.1 e.2.1 e.2.2, B,
            D ∪ oddCycle I V (V.min' h) e.1 e.2.1 e.2.2)
        | none => (V \ (altLayers I V (V.min' h) (bestLayer I V (V.min' h) l) ∪
              nbSetIn I V (altLayers I V (V.min' h) (bestLayer I V (V.min' h) l))),
            B ∪ altLayers I V (V.min' h) (bestLayer I V (V.min' h) l), D) := by
      unfold isStep; exact dif_pos h
    rw [hd]
    unfold isStepL phi
    simp only [nonemptyL_rep, h, decide_true, if_true]
    rw [minL_rep I A P V h, intraEdgeL_eq I A P hA]
    cases he : intraEdge I V (V.min' h) l with
    | none =>
      simp only [Option.map_none]
      rw [bestLayerL_eq I A P hA, altLayersL_eq I A P hA, nbSetInL_rep I A P hA, unionL_rep,
        diffL_rep, unionL_rep]
    | some e =>
      obtain ⟨i, a, b⟩ := e
      simp only [Option.map_some]
      rw [oddCycleL_eq I A P hA, diffL_rep, unionL_rep]
  · have hd : isStep I l (V, B, D) = (V, B, D) := by
      unfold isStep; exact dif_neg h
    rw [hd]
    unfold isStepL phi
    simp [nonemptyL_rep, h]
theorem approxISL_eq (hA : AdjRep I A) (l : ℕ) (T : Finset (Fin I.n)) :
    approxISL (ctxOf I A P) l (rep T) = rep (approxIS I l T) := by
  unfold approxISL approxIS
  rw [cardL_rep, emptyL_eq]
  have hs : Function.Semiconj (phi I) (isStep I l) (isStepL (ctxOf I A P) l) :=
    fun p => (isStepL_eq I A P hA l p).symm
  have := hs.iterate_right (T.card + 1) (T, ∅, ∅)
  have h2 : ((isStepL (ctxOf I A P) l)^[T.card + 1] (rep T, rep ∅, rep ∅)) =
      phi I ((isStep I l)^[T.card + 1] (T, ∅, ∅)) := this.symm
  rw [h2]; rfl
theorem inBinL_eq (m i d : ℕ) : inBinL m i d = decide (inBin m i d) := by
  simp [inBinL, inBin, binLoL, binLo, Bool.decide_and]
theorem tripleSetsL_eq (hA : AdjRep I A) (v : Fin I.n) (i j : ℕ) :
    tripleSetsL (ctxOf I A P) P.binM v.val i j =
      (rep (tripleSets I P v i j).1, rep (tripleSets I P v i j).2) := by
  have h1 : filterL (ctxOf I A P) (nbL (ctxOf I A P) v.val)
      (fun w => inBinL P.binM j (degL (ctxOf I A P) (univL (ctxOf I A P)) w)) =
      rep ((nb I v).filter (fun w => inBin P.binM j (deg I Finset.univ w))) := by
    rw [nbL_rep I A P hA, filterL_rep]
    congr 1
    ext w
    simp only [Finset.mem_filter, univL_eq, degL_rep I A P hA, inBinL_eq, decide_eq_true_eq]
  unfold tripleSetsL tripleSets
  rw [h1, univL_eq, filterL_rep]
  congr 2
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, degL_rep I A P hA, inBinL_eq,
    decide_eq_true_eq]
theorem tripleListL_eq :
    tripleListL (ctxOf I A P) P.binM =
      (tripleList I P).map (fun x => (x.1.val, x.2.1, x.2.2)) := by
  unfold tripleListL tripleList numBins
  rw [show (ctxOf I A P).1.1 = I.n from rfl, List.map_flatMap,
    ← List.map_coe_finRange_eq_range (n := I.n), List.flatMap_map]
  congr 1; funext v
  rw [List.map_flatMap]
  congr 1; funext i
  rw [List.map_map]; rfl
theorem tripleRunL_eq (hA : AdjRep I A) (v : Fin I.n) (i j : ℕ) :
    tripleRunL (ctxOf I A P) P.lIS P.binM P.rounds v.val i j = tripleRun I P v i j := by
  unfold tripleRunL tripleRun
  rw [tripleSetsL_eq I A P hA]
  simp only [approxISL_eq I A P hA, independentL_rep I A P hA, cardL_rep, encSetL_rep,
    regularize_mirror I A P hA, rounds_mirror I A P hA]
  rw [show (ctxOf I A P).1.1 = I.n from rfl, show (ctxOf I A P).2.1 = P.kk I.n from rfl]
  by_cases h1 : Independent I (approxIS I P.lIS (tripleSets I P v i j).2) <;>
  by_cases h2 : I.n ≤ P.kk I.n * (approxIS I P.lIS (tripleSets I P v i j).2).card <;>
  simp [h1, h2]
end DNR4
open DNR4 in
theorem alg_mirror (I : Graph3) (A : List Bool) (P : Prm) (hA : AdjRep I A) :
    algL (prmT P) I.n A = alg P I := by
  have hc : mkCtx (prmT P) I.n A = ctxOf I A P := by
    simp [mkCtx, ctxOf, prmT, Prm.kk, Prm.psi, irootL_eq]
  unfold algL
  rw [hc]
  unfold algCtxL alg
  simp only [prmT]
  rw [commonPhase_mirror I A P hA, tripleListL_eq I A P, List.findSome?_map]
  have : (fun x => tripleRunL (ctxOf I A P) P.lIS P.binM P.rounds x.1 x.2.1 x.2.2) ∘
      (fun x : Fin I.n × ℕ × ℕ => (x.1.val, x.2.1, x.2.2)) =
      fun x => tripleRun I P x.1 x.2.1 x.2.2 := by
    funext x; simp [tripleRunL_eq I A P hA]
  rw [this]
  rfl
end RecGaussColoring.Main.DNR

end DNAnc16_0
end DNAp16

section DNAp17
set_option autoImplicit false
open Turing.MultiTapeTM
open Encoding (encRat)
namespace RecGaussColoring.Main.DNR
abbrev encCtx : Ctx ↪ List Bool := encPair (encPair encUnary encBits) (encPair encUnary encUnary)
abbrev encOut : List ℤ ↪ List Bool := encList encIntBin
abbrev encMCt : (ℕ × List ℤ) ↪ List Bool := encPair encUnary encOut
abbrev encRT : RT ↪ List Bool := encPair encUnary (encPair encOut (encPair encBits encBits))
section base
variable {γ : Type} {enc : γ ↪ List Bool} {c : γ → Ctx} {X Y : γ → List Bool} {u v : γ → ℕ}
end base
end RecGaussColoring.Main.DNR


end DNAp17

section DNAp18
set_option autoImplicit false
open Turing.MultiTapeTM
open Encoding (encRat)
namespace RecGaussColoring.Main.DNR
section base
variable {γ : Type} {enc : γ ↪ List Bool} {c : γ → Ctx} {X Y : γ → List Bool} {u v : γ → ℕ}
@[fun_prop] theorem adjL_poly (hc : ComputableInPolyTime c enc encCtx) (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => adjL (c x) (u x) (v x)) enc encBool := by
  unfold adjL; fun_prop
@[fun_prop] theorem memL_poly (hX : ComputableInPolyTime X enc encBits) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => memL (X x) (v x)) enc encBool := by
  unfold memL; fun_prop
@[fun_prop] theorem cardL_poly (hc : ComputableInPolyTime c enc encCtx) (hX : ComputableInPolyTime X enc encBits) :
    ComputableInPolyTime (fun x => cardL (c x) (X x)) enc encUnary := by
  unfold cardL memL; fun_prop
theorem ofPred_poly {p : γ → ℕ → Bool} (hc : ComputableInPolyTime c enc encCtx)
    (hp : ComputableInPolyTime (fun q : γ × ℕ => p q.1 q.2) (encPair enc encUnary) encBool) :
    ComputableInPolyTime (fun x => ofPred (c x) (p x)) enc encBits := by
  unfold ofPred
  have h : ComputableInPolyTime (fun x => (List.range (c x).1.1).map (p x)) enc (encList encBool) :=
    ComputableInPolyTime.mapWithInput (by fun_prop) hp
  exact (ComputableInPolyTime.listToBits).comp h
@[fun_prop] theorem univL_poly (hc : ComputableInPolyTime c enc encCtx) :
    ComputableInPolyTime (fun x => univL (c x)) enc encBits := by
  unfold univL; exact ofPred_poly hc (by fun_prop)
@[fun_prop] theorem emptyL_poly (hc : ComputableInPolyTime c enc encCtx) :
    ComputableInPolyTime (fun x => emptyL (c x)) enc encBits := by
  unfold emptyL; exact ofPred_poly hc (by fun_prop)
@[fun_prop] theorem singleL_poly (hc : ComputableInPolyTime c enc encCtx) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => singleL (c x) (v x)) enc encBits := by
  unfold singleL; exact ofPred_poly hc (by fun_prop)
@[fun_prop] theorem interL_poly (hc : ComputableInPolyTime c enc encCtx) (hX : ComputableInPolyTime X enc encBits)
    (hY : ComputableInPolyTime Y enc encBits) :
    ComputableInPolyTime (fun x => interL (c x) (X x) (Y x)) enc encBits := by
  unfold interL; exact ofPred_poly hc (by unfold memL; fun_prop)
@[fun_prop] theorem unionL_poly (hc : ComputableInPolyTime c enc encCtx) (hX : ComputableInPolyTime X enc encBits)
    (hY : ComputableInPolyTime Y enc encBits) :
    ComputableInPolyTime (fun x => unionL (c x) (X x) (Y x)) enc encBits := by
  unfold unionL; exact ofPred_poly hc (by unfold memL; fun_prop)
@[fun_prop] theorem diffL_poly (hc : ComputableInPolyTime c enc encCtx) (hX : ComputableInPolyTime X enc encBits)
    (hY : ComputableInPolyTime Y enc encBits) :
    ComputableInPolyTime (fun x => diffL (c x) (X x) (Y x)) enc encBits := by
  unfold diffL; exact ofPred_poly hc (by unfold memL; fun_prop)
@[fun_prop] theorem insertL_poly (hc : ComputableInPolyTime c enc encCtx) (hv : ComputableInPolyTime v enc encUnary)
    (hX : ComputableInPolyTime X enc encBits) :
    ComputableInPolyTime (fun x => insertL (c x) (v x) (X x)) enc encBits := by
  unfold insertL; exact ofPred_poly hc (by unfold memL; fun_prop)
@[fun_prop] theorem subsetL_poly (hc : ComputableInPolyTime c enc encCtx) (hX : ComputableInPolyTime X enc encBits)
    (hY : ComputableInPolyTime Y enc encBits) :
    ComputableInPolyTime (fun x => subsetL (c x) (X x) (Y x)) enc encBool := by
  unfold subsetL memL; fun_prop
@[fun_prop] theorem nonemptyL_poly (hc : ComputableInPolyTime c enc encCtx) (hX : ComputableInPolyTime X enc encBits) :
    ComputableInPolyTime (fun x => nonemptyL (c x) (X x)) enc encBool := by
  unfold nonemptyL memL; fun_prop
@[fun_prop] theorem nbInL_poly (hc : ComputableInPolyTime c enc encCtx) (hY : ComputableInPolyTime Y enc encBits)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => nbInL (c x) (Y x) (v x)) enc encBits := by
  unfold nbInL; exact ofPred_poly hc (by unfold memL adjL; fun_prop)
@[fun_prop] theorem nbL_poly (hc : ComputableInPolyTime c enc encCtx) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => nbL (c x) (v x)) enc encBits := by
  unfold nbL; exact nbInL_poly hc (univL_poly hc) hv
@[fun_prop] theorem nbSetInL_poly (hc : ComputableInPolyTime c enc encCtx) (hY : ComputableInPolyTime Y enc encBits)
    (hX : ComputableInPolyTime X enc encBits) :
    ComputableInPolyTime (fun x => nbSetInL (c x) (Y x) (X x)) enc encBits := by
  unfold nbSetInL; exact ofPred_poly hc (by unfold memL adjL; fun_prop)
@[fun_prop] theorem degL_poly (hc : ComputableInPolyTime c enc encCtx) (hY : ComputableInPolyTime Y enc encBits)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => degL (c x) (Y x) (v x)) enc encUnary := by
  unfold degL; exact cardL_poly hc (nbInL_poly hc hY hv)
lemma sum_le_length_encList (l : List ℕ) : l.sum ≤ (encList encUnary l).length := by
  rw [length_encList]
  have : ∀ l : List ℕ, l.sum ≤ (l.map fun a => 2 * (encUnary a).length + 1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.sum_cons, List.map_cons, encUnary_apply, List.length_replicate] at ih ⊢
      omega
  exact this l
theorem unary_sum_poly : ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have h := (ComputableTidilyInPolyTime.foldl_spec (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) (list := fun l : List ℕ => l) (init := fun _ => 0)
    (step := fun s v => s + v) ComputableTidilyInPolyTime.id'
    (ComputableTidilyInPolyTime.const 0)
    (ComputableInPolyTime.tidy (by fun_prop))
    (fun _ consumed st => st = consumed.sum) (fun _ => rfl)
    (fun x consumed st v _ h => by simp [h])
    (size := fun l => (encList encUnary l).length)
    (PolyBounded.of_forall_le 1 1 (fun _ => by nlinarith))
    (fun x consumed st hpre h => by
      simp only [encUnary_apply, List.length_replicate, h]
      obtain ⟨t, rfl⟩ := hpre
      have := sum_le_length_encList (consumed ++ t)
      simp only [List.sum_append] at this
      omega)).1
  have e : (fun l : List ℕ => l.foldl (fun s v => s + v) 0) = List.sum := by
    funext l; rw [List.sum_eq_foldl]
  rw [e] at h
  exact ComputableInPolyTime.of_tidy h
@[fun_prop] theorem edgeCountL_poly (hc : ComputableInPolyTime c enc encCtx) (hX : ComputableInPolyTime X enc encBits)
    (hY : ComputableInPolyTime Y enc encBits) :
    ComputableInPolyTime (fun x => edgeCountL (c x) (X x) (Y x)) enc encUnary := by
  unfold edgeCountL
  have hd : ComputableInPolyTime (fun q : γ × ℕ => degL (c q.1) (X q.1) q.2)
      (encPair enc encUnary) encUnary :=
    degL_poly (hc.comp (ComputableInPolyTime.fst enc encUnary))
      (hX.comp (ComputableInPolyTime.fst enc encUnary)) (ComputableInPolyTime.snd enc encUnary)
  have hm : ComputableInPolyTime (fun x => (List.range (c x).1.1).map
      (fun t => if memL (Y x) t then degL (c x) (X x) t else 0)) enc (encList encUnary) := by
    apply ComputableInPolyTime.mapWithInput (by fun_prop)
    have hb : ComputableInPolyTime (fun q : γ × ℕ => memL (Y q.1) q.2) (encPair enc encUnary) encBool :=
      memL_poly (hY.comp (ComputableInPolyTime.fst enc encUnary)) (ComputableInPolyTime.snd enc encUnary)
    exact ComputableInPolyTime.ite' hb hd (by fun_prop)
  exact unary_sum_poly.comp hm
@[fun_prop] theorem encSetL_poly (hc : ComputableInPolyTime c enc encCtx) (hX : ComputableInPolyTime X enc encBits) :
    ComputableInPolyTime (fun x => encSetL (c x) (X x)) enc encOut := by
  unfold encSetL memL; fun_prop
@[fun_prop] theorem independentL_poly (hc : ComputableInPolyTime c enc encCtx) (hX : ComputableInPolyTime X enc encBits) :
    ComputableInPolyTime (fun x => independentL (c x) (X x)) enc encBool := by
  unfold independentL memL adjL; fun_prop
@[fun_prop] theorem neighborsL_poly (hc : ComputableInPolyTime c enc encCtx) (hX : ComputableInPolyTime X enc encBits) :
    ComputableInPolyTime (fun x => neighborsL (c x) (X x)) enc encBits := by
  unfold neighborsL; exact ofPred_poly hc (by unfold memL adjL; fun_prop)
@[fun_prop] theorem minL_poly (hc : ComputableInPolyTime c enc encCtx) (hX : ComputableInPolyTime X enc encBits) :
    ComputableInPolyTime (fun x => minL (c x) (X x)) enc encUnary := by
  unfold minL firstInL
  have hf : ComputableInPolyTime (fun x => (List.range (c x).1.1).find? (memL (X x))) enc
      (encOption encUnary) :=
    ComputableInPolyTime.findWithInput (by fun_prop)
      (memL_poly (hX.comp (ComputableInPolyTime.fst enc encUnary)) (ComputableInPolyTime.snd enc encUnary))
  have h0 : ComputableInPolyTime (fun _ : γ => (0 : ℕ)) enc encUnary := by fun_prop
  exact ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.optionGetDWithInput hf.tidy h0.tidy)
@[fun_prop] theorem natCast_unary_poly (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x => ((u x : ℕ) : ℚ)) enc encRat :=
  ComputableInPolyTime.rat_natCast' (ComputableInPolyTime.unary_to_binary.comp hu)
end base
end RecGaussColoring.Main.DNR


end DNAp18

section DNAp19
set_option autoImplicit false
open Turing.MultiTapeTM
open Encoding (encRat)
namespace RecGaussColoring.Main.DNR
namespace DNR6
abbrev encBB : (List Bool × List Bool) ↪ List Bool := encPair encBits encBits
abbrev encCW : (Ctx × List Bool) ↪ List Bool := encPair encCtx encBits
lemma ofPred_length (c : Ctx) (p : ℕ → Bool) : (ofPred c p).length = c.1.1 := by
  simp [ofPred]
lemma n_le_encCtx (c : Ctx) : c.1.1 ≤ (encCtx c).length := by
  simp only [encCtx, length_encPair, encUnary_apply, List.length_replicate]; omega
variable {γ : Type} {enc : γ ↪ List Bool} {c : γ → Ctx} {X Y W : γ → List Bool} {u v i : γ → ℕ}
theorem fstP : ComputableInPolyTime (fun q : γ × ℕ => q.1) (encPair enc encUnary) enc :=
  ComputableInPolyTime.fst enc encUnary
theorem sndP : ComputableInPolyTime (fun q : γ × ℕ => q.2) (encPair enc encUnary) encUnary :=
  ComputableInPolyTime.snd enc encUnary
theorem bfsStep_poly : ComputableInPolyTime
    (fun p : (Ctx × List Bool) × (List Bool × List Bool) => bfsStepL p.1.1 p.1.2 p.2)
    (encPair encCW encBB) encBB := by
  unfold bfsStepL
  have hc : ComputableInPolyTime (fun p : (Ctx × List Bool) × (List Bool × List Bool) => p.1.1)
      (encPair encCW encBB) encCtx := by fun_prop
  have hW : ComputableInPolyTime (fun p : (Ctx × List Bool) × (List Bool × List Bool) => p.1.2)
      (encPair encCW encBB) encBits := by fun_prop
  have h1 : ComputableInPolyTime (fun p : (Ctx × List Bool) × (List Bool × List Bool) => p.2.1)
      (encPair encCW encBB) encBits := by fun_prop
  have h2 : ComputableInPolyTime (fun p : (Ctx × List Bool) × (List Bool × List Bool) => p.2.2)
      (encPair encCW encBB) encBits := by fun_prop
  have hN := nbSetInL_poly hc hW h1
  have hD := diffL_poly hc hN h2
  exact hD.prod (unionL_poly hc h2 hD)
theorem bfsL_poly : ComputableInPolyTime
    (fun x : (Ctx × List Bool) × (ℕ × ℕ) => bfsL x.1.1 x.1.2 x.2.1 x.2.2)
    (encPair encCW (encPair encUnary encUnary)) encBB := by
  unfold bfsL
  have hc : ComputableInPolyTime (fun x : (Ctx × List Bool) × (ℕ × ℕ) => x.1.1)
      (encPair encCW (encPair encUnary encUnary)) encCtx := by fun_prop
  have hv : ComputableInPolyTime (fun x : (Ctx × List Bool) × (ℕ × ℕ) => x.2.1)
      (encPair encCW (encPair encUnary encUnary)) encUnary := by fun_prop
  have hs := singleL_poly hc hv
  have := (ComputableInPolyTime.iterateWith_spec
    (encIn := encPair encCW (encPair encUnary encUnary)) (encState := encBB) (encPar := encCW)
    (par := fun x => x.1) (count := fun x => x.2.2)
    (init := fun x => (singleL x.1.1 x.2.1, singleL x.1.1 x.2.1))
    (step := fun p st => bfsStepL p.1 p.2 st)
    (by fun_prop) (by fun_prop) (hs.prod hs) bfsStep_poly
    (fun x _ st => st.1.length = x.1.1.1.1 ∧ st.2.length = x.1.1.1.1)
    (fun x => by simp [singleL, ofPred_length])
    (fun x _ st _ _ => by simp [bfsStepL, diffL, unionL, ofPred_length])
    (size := fun x => 2 * (encPair encCW (encPair encUnary encUnary) x).length + 2) ?_ ?_).1
  · exact this
  · exact PolyBounded.of_forall_le 2 1 (fun x => by nlinarith)
  · intro x _ st _ ⟨h1, h2⟩
    have := n_le_encCtx x.1.1
    simp only [encBB, length_encPair, encBits_apply, h1, h2, encCW] at this ⊢
    omega
theorem layerL_p : ComputableInPolyTime
    (fun x : (Ctx × List Bool) × (ℕ × ℕ) => layerL x.1.1 x.1.2 x.2.1 x.2.2)
    (encPair (encPair encCtx encBits) (encPair encUnary encUnary)) encBits := by
  unfold layerL
  exact (ComputableInPolyTime.fst encBits encBits).comp bfsL_poly
theorem ballL_poly : ComputableInPolyTime
    (fun x : (Ctx × List Bool) × (ℕ × ℕ) => ballL x.1.1 x.1.2 x.2.1 x.2.2)
    (encPair (encPair encCtx encBits) (encPair encUnary encUnary)) encBits := by
  unfold ballL
  exact (ComputableInPolyTime.snd encBits encBits).comp bfsL_poly
theorem layerL_gen (hc : ComputableInPolyTime c enc encCtx) (hW : ComputableInPolyTime W enc encBits)
    (hv : ComputableInPolyTime v enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => layerL (c x) (W x) (v x) (i x)) enc encBits := by
  have h := layerL_p.comp ((hc.prod hW).prod (hv.prod hi))
  exact h
theorem ballL_gen (hc : ComputableInPolyTime c enc encCtx) (hW : ComputableInPolyTime W enc encBits)
    (hv : ComputableInPolyTime v enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => ballL (c x) (W x) (v x) (i x)) enc encBits := by
  have h := ballL_poly.comp ((hc.prod hW).prod (hv.prod hi))
  exact h
theorem evenLayersL_gen (hc : ComputableInPolyTime c enc encCtx) (hW : ComputableInPolyTime W enc encBits)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => evenLayersL (c x) (W x) (v x)) enc encBits := by
  unfold evenLayersL
  apply ofPred_poly hc
  have hc1 : ComputableInPolyTime (fun q : γ × ℕ => c q.1) (encPair enc encUnary) encCtx := hc.comp fstP
  have hW1 : ComputableInPolyTime (fun q : γ × ℕ => W q.1) (encPair enc encUnary) encBits := hW.comp fstP
  have hv1 : ComputableInPolyTime (fun q : γ × ℕ => v q.1) (encPair enc encUnary) encUnary := hv.comp fstP
  apply ComputableInPolyTime.anyWithInput
  · fun_prop
  · 
    have hc2 : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => c r.1.1) (encPair (encPair enc encUnary) encUnary)
        encCtx := hc1.comp fstP
    have hW2 : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => W r.1.1)
        (encPair (encPair enc encUnary) encUnary) encBits := hW1.comp fstP
    have hv2 : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => v r.1.1)
        (encPair (encPair enc encUnary) encUnary) encUnary := hv1.comp fstP
    have hx : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => r.1.2)
        (encPair (encPair enc encUnary) encUnary) encUnary := sndP.comp fstP
    have hi2 : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => r.2)
        (encPair (encPair enc encUnary) encUnary) encUnary := sndP
    have hL := layerL_gen hc2 hW2 hv2 hi2
    have hm := memL_poly hL hx
    have hmod : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => r.2 % 2 == 0)
        (encPair (encPair enc encUnary) encUnary) encBool := by fun_prop
    exact ComputableInPolyTime.bool_and' hmod hm
def tcStep (c : Ctx) (st : List Bool × List Bool) : List Bool × List Bool :=
  if nonemptyL c st.1 then
    (diffL c st.1 (ballL c st.1 (minL c st.1) c.1.1), unionL c st.2 (evenLayersL c st.1 (minL c st.1)))
  else st
lemma tcStep_iter_fix (c : Ctx) (st : List Bool × List Bool) (h : nonemptyL c st.1 = false) (f : ℕ) :
    (tcStep c)^[f] st = st := by
  induction f with
  | zero => rfl
  | succ f ih => rw [Function.iterate_succ_apply]; simp only [tcStep, h]; exact ih
lemma twoColorAux_eq (c : Ctx) (f : ℕ) (R A : List Bool) :
    twoColorAuxL c f R A = ((tcStep c)^[f] (R, A)).2 := by
  induction f generalizing R A with
  | zero => rfl
  | succ f ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : nonemptyL c R = true
    · simp only [twoColorAuxL, h, if_true, tcStep]; exact ih _ _
    · have h' : nonemptyL c R = false := by simpa using h
      simp only [twoColorAuxL, h', tcStep, Bool.false_eq_true, if_false]
      rw [tcStep_iter_fix c (R, A) h' f]
theorem tcStep_poly : ComputableInPolyTime (fun p : Ctx × (List Bool × List Bool) => tcStep p.1 p.2)
    (encPair encCtx encBB) encBB := by
  unfold tcStep
  have hc : ComputableInPolyTime (fun p : Ctx × (List Bool × List Bool) => p.1)
      (encPair encCtx encBB) encCtx := by fun_prop
  have hR : ComputableInPolyTime (fun p : Ctx × (List Bool × List Bool) => p.2.1)
      (encPair encCtx encBB) encBits := by fun_prop
  have hA : ComputableInPolyTime (fun p : Ctx × (List Bool × List Bool) => p.2.2)
      (encPair encCtx encBB) encBits := by fun_prop
  have hn : ComputableInPolyTime (fun p : Ctx × (List Bool × List Bool) => p.1.1.1)
      (encPair encCtx encBB) encUnary := by fun_prop
  have hm := minL_poly hc hR
  have hB := ballL_gen hc hR hm hn
  have hE := evenLayersL_gen hc hR hm
  have hT := (diffL_poly hc hR hB).prod (unionL_poly hc hA hE)
  exact ComputableInPolyTime.ite' (nonemptyL_poly hc hR) hT (hR.prod hA)
theorem twoColorSetL_gen (hc : ComputableInPolyTime c enc encCtx) (hW : ComputableInPolyTime W enc encBits) :
    ComputableInPolyTime (fun x => twoColorSetL (c x) (W x)) enc encBits := by
  unfold twoColorSetL
  simp only [twoColorAux_eq]
  have hcnt : ComputableInPolyTime (fun x => cardL (c x) (W x) + 1) enc encUnary := by
    have h1 : ComputableInPolyTime (fun _ : γ => (1 : ℕ)) enc encUnary := by fun_prop
    exact ComputableInPolyTime.unary_add' (cardL_poly hc hW) h1
  have hit := (ComputableInPolyTime.iterateWith_spec (encIn := enc) (encState := encBB) (encPar := encCtx)
    (par := c) (count := fun x => cardL (c x) (W x) + 1)
    (init := fun x => (W x, emptyL (c x)))
    (step := fun p st => tcStep p st)
    hc hcnt (hW.prod (emptyL_poly hc)) tcStep_poly
    (fun x _ st => st.1.length ≤ (W x).length + (c x).1.1 ∧ st.2.length = (c x).1.1)
    (fun x => by simp [emptyL, ofPred_length])
    (fun x _ st _ ⟨h1, h2⟩ => by
      unfold tcStep
      split_ifs
      · simp [diffL, unionL, ofPred_length]
      · exact ⟨h1, h2⟩)
    (size := fun x => 3 * ((encBits (W x)).length + (encCtx (c x)).length) + 1) ?_ ?_).1
  · have h2 := (ComputableInPolyTime.snd encBits encBits).comp hit
    exact interL_poly hc h2 hW
  · exact (((hW.polyBounded_length.add hc.polyBounded_length).mul (PolyBounded.const 3)).add
      (PolyBounded.const 1)).mono (fun x => by (try dsimp only); omega)
  · intro x _ st _ ⟨h1, h2⟩
    have := n_le_encCtx (c x)
    simp only [encBB, length_encPair, encBits_apply] at this ⊢
    omega
theorem twoColorSideL_gen (hc : ComputableInPolyTime c enc encCtx) (hW : ComputableInPolyTime W enc encBits) :
    ComputableInPolyTime (fun x => twoColorSideL (c x) (W x)) enc (encOption encBits) := by
  unfold twoColorSideL
  have hS := twoColorSetL_gen hc hW
  have hb := ComputableInPolyTime.bool_and' (independentL_poly hc hS) (independentL_poly hc (diffL_poly hc hW hS))
  exact ComputableInPolyTime.ite' hb ((ComputableInPolyTime.optionSome encBits).comp hS) (by fun_prop)
theorem ite_prop {β : Type} {encB : β ↪ List Bool} {p : γ → Prop} [∀ x, Decidable (p x)] {f g : γ → β}
    (hb : ComputableInPolyTime (fun x => decide (p x)) enc encBool)
    (hf : ComputableInPolyTime f enc encB) (hg : ComputableInPolyTime g enc encB) :
    ComputableInPolyTime (fun x => if p x then f x else g x) enc encB := by
  have := ComputableInPolyTime.ite' hb hf hg
  simpa only [decide_eq_true_eq] using this
theorem natInt_unary : ComputableInPolyTime (fun n : ℕ => (n : ℤ)) encUnary encIntBin :=
  ComputableInPolyTime.intBin_natCast.comp ComputableInPolyTime.unary_to_binary
theorem consP {hd : γ → ℤ} {tl : γ → List ℤ} (hh : ComputableInPolyTime hd enc encIntBin)
    (ht : ComputableInPolyTime tl enc encOut) :
    ComputableInPolyTime (fun x => hd x :: tl x) enc encOut :=
  ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.cons' hh.tidy ht.tidy)
theorem cstP {β : Type} {encB : β ↪ List Bool} (b : β) :
    ComputableInPolyTime (fun _ : γ => b) enc encB := by fun_prop
theorem bigSideL_gen {N S : γ → List Bool} (hc : ComputableInPolyTime c enc encCtx)
    (hN : ComputableInPolyTime N enc encBits) (hS : ComputableInPolyTime S enc encBits) :
    ComputableInPolyTime (fun x => bigSideL (c x) (N x) (S x)) enc encBits := by
  unfold bigSideL
  have hD := diffL_poly hc hN hS
  exact ite_prop (ComputableInPolyTime.unary_le' (cardL_poly hc hD) (cardL_poly hc hS)) hS hD
lemma mcTestL_eq (c : Ctx) (X : List Bool) : mcTestL c X =
    if (!independentL c X) = true then (1, [])
    else if (nonemptyL c X && decide (cardL c (neighborsL c X) ≤ c.2.1 * cardL c X)) = true then
      (0, 2 :: encSetL c X)
    else (twoColorSideL c (neighborsL c X)).elim (1, []) (fun S =>
      if c.1.1 ≤ c.2.1 * cardL c (bigSideL c (neighborsL c X) S) then
        (0, 1 :: encSetL c (bigSideL c (neighborsL c X) S))
      else (2, [])) := by
  unfold mcTestL
  cases twoColorSideL c (neighborsL c X) <;> rfl
theorem mcTestL_gen (hc : ComputableInPolyTime c enc encCtx) (hX : ComputableInPolyTime X enc encBits) :
    ComputableInPolyTime (fun x => mcTestL (c x) (X x)) enc encMCt := by
  simp only [mcTestL_eq]
  have hI := independentL_poly hc hX
  have hNE := nonemptyL_poly hc hX
  have hN := neighborsL_poly hc hX
  have hcN := cardL_poly hc hN
  have hcX := cardL_poly hc hX
  have hkk : ComputableInPolyTime (fun x => (c x).2.1) enc encUnary := by fun_prop
  have hn : ComputableInPolyTime (fun x => (c x).1.1) enc encUnary := by fun_prop
  have hE := encSetL_poly hc hX
  have hle : ComputableInPolyTime (fun x => decide (cardL (c x) (neighborsL (c x) (X x)) ≤
      (c x).2.1 * cardL (c x) (X x))) enc encBool :=
    ComputableInPolyTime.unary_le' hcN (ComputableInPolyTime.unary_mul' hkk hcX)
  have hT := twoColorSideL_gen hc hN
  have hc1 : ComputableInPolyTime (fun q : γ × List Bool => c q.1) (encPair enc encBits) encCtx :=
    hc.comp (ComputableInPolyTime.fst enc encBits)
  have hN1 : ComputableInPolyTime (fun q : γ × List Bool => neighborsL (c q.1) (X q.1))
      (encPair enc encBits) encBits := hN.comp (ComputableInPolyTime.fst enc encBits)
  have hS1 : ComputableInPolyTime (fun q : γ × List Bool => q.2) (encPair enc encBits) encBits :=
    ComputableInPolyTime.snd enc encBits
  have hB := bigSideL_gen hc1 hN1 hS1
  have hcB := cardL_poly hc1 hB
  have hEB := encSetL_poly hc1 hB
  have hkk1 : ComputableInPolyTime (fun q : γ × List Bool => (c q.1).2.1) (encPair enc encBits) encUnary :=
    hkk.comp (ComputableInPolyTime.fst enc encBits)
  have hn1 : ComputableInPolyTime (fun q : γ × List Bool => (c q.1).1.1) (encPair enc encBits) encUnary :=
    hn.comp (ComputableInPolyTime.fst enc encBits)
  have hbody : ComputableInPolyTime (fun q : γ × List Bool =>
      if (c q.1).1.1 ≤ (c q.1).2.1 * cardL (c q.1) (bigSideL (c q.1) (neighborsL (c q.1) (X q.1)) q.2) then
        ((0 : ℕ), (1 : ℤ) :: encSetL (c q.1) (bigSideL (c q.1) (neighborsL (c q.1) (X q.1)) q.2))
      else ((2 : ℕ), ([] : List ℤ))) (encPair enc encBits) encMCt := by
    exact ite_prop (ComputableInPolyTime.unary_le' hn1 (ComputableInPolyTime.unary_mul' hkk1 hcB))
      ((cstP (0 : ℕ)).prod (consP (cstP (1 : ℤ)) hEB)) (cstP ((2 : ℕ), ([] : List ℤ)))
  have hel : ComputableInPolyTime (fun x => (twoColorSideL (c x) (neighborsL (c x) (X x))).elim
      ((1 : ℕ), ([] : List ℤ)) (fun S =>
      if (c x).1.1 ≤ (c x).2.1 * cardL (c x) (bigSideL (c x) (neighborsL (c x) (X x)) S) then
        ((0 : ℕ), (1 : ℤ) :: encSetL (c x) (bigSideL (c x) (neighborsL (c x) (X x)) S))
      else ((2 : ℕ), ([] : List ℤ)))) enc encMCt :=
    ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.optionElimWithInput hT.tidy
      (cstP ((1 : ℕ), ([] : List ℤ))).tidy hbody.tidy)
  exact ComputableInPolyTime.ite' (ComputableInPolyTime.bool_not.comp hI) (cstP ((1 : ℕ), ([] : List ℤ)))
    (ComputableInPolyTime.ite' (ComputableInPolyTime.bool_and' hNE hle)
      ((cstP (0 : ℕ)).prod (consP (cstP (2 : ℤ)) hE)) hel)
theorem mcTestL_p : ComputableInPolyTime (fun x : Ctx × List Bool => mcTestL x.1 x.2)
    (encPair encCtx encBits) encMCt :=
  mcTestL_gen (ComputableInPolyTime.fst encCtx encBits) (ComputableInPolyTime.snd encCtx encBits)
lemma findSome_eq {α β : Type} (l : List α) (f : α → Option β) :
    l.findSome? f = (l.find? (fun a => (f a).isSome)).elim none f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons, List.find?_cons]
    cases h : f a <;> simp [h, ih]
lemma cpPairL_eq (c : Ctx) (u v : ℕ) : cpPairL c u v =
    if (decide (u < v) && decide (c.2.2 ≤ cardL c (interL c (nbL c u) (nbL c v)))) = true then
      (if (mcTestL c (interL c (nbL c u) (nbL c v))).1 == 0 then
        some (mcTestL c (interL c (nbL c u) (nbL c v))).2
      else if (mcTestL c (interL c (nbL c u) (nbL c v))).1 == 1 then some [3, (u : ℤ), (v : ℤ)]
      else none)
    else none := by
  unfold cpPairL
  generalize (mcTestL c (interL c (nbL c u) (nbL c v))) = r
  obtain ⟨t, o⟩ := r
  rcases t with _ | _ | t <;> simp
theorem cpPairL_poly : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => cpPairL q.1.1 q.1.2 q.2)
    (encPair (encPair encCtx encUnary) encUnary) (encOption encOut) := by
  simp only [cpPairL_eq]
  have hc : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => q.1.1)
      (encPair (encPair encCtx encUnary) encUnary) encCtx := by fun_prop
  have hu : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => q.1.2)
      (encPair (encPair encCtx encUnary) encUnary) encUnary := by fun_prop
  have hv : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => q.2)
      (encPair (encPair encCtx encUnary) encUnary) encUnary := by fun_prop
  have hpsi : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => q.1.1.2.2)
      (encPair (encPair encCtx encUnary) encUnary) encUnary := by fun_prop
  have hI := interL_poly hc (nbL_poly hc hu) (nbL_poly hc hv)
  have hcI := cardL_poly hc hI
  have hM := mcTestL_gen hc hI
  have hM1 : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => (mcTestL q.1.1 (interL q.1.1 (nbL q.1.1 q.1.2)
      (nbL q.1.1 q.2))).1) (encPair (encPair encCtx encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.fst encUnary encOut).comp hM
  have hM2 : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => (mcTestL q.1.1 (interL q.1.1 (nbL q.1.1 q.1.2)
      (nbL q.1.1 q.2))).2) (encPair (encPair encCtx encUnary) encUnary) encOut :=
    (ComputableInPolyTime.snd encUnary encOut).comp hM
  have hui := natInt_unary.comp hu
  have hvi := natInt_unary.comp hv
  have hlt := ComputableInPolyTime.unary_lt' hu hv
  have hle := ComputableInPolyTime.unary_le' hpsi hcI
  have hb0 : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => (mcTestL q.1.1 (interL q.1.1 (nbL q.1.1 q.1.2)
      (nbL q.1.1 q.2))).1 == 0) (encPair (encPair encCtx encUnary) encUnary) encBool :=
    ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.unary_beq hM1.tidy (cstP 0).tidy)
  have hb1 : ComputableInPolyTime (fun q : (Ctx × ℕ) × ℕ => (mcTestL q.1.1 (interL q.1.1 (nbL q.1.1 q.1.2)
      (nbL q.1.1 q.2))).1 == 1) (encPair (encPair encCtx encUnary) encUnary) encBool :=
    ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.unary_beq hM1.tidy (cstP 1).tidy)
  exact ComputableInPolyTime.ite' (ComputableInPolyTime.bool_and' hlt hle)
    (ComputableInPolyTime.ite' hb0 ((ComputableInPolyTime.optionSome encOut).comp hM2)
      (ComputableInPolyTime.ite' hb1 ((ComputableInPolyTime.optionSome encOut).comp
        (consP (cstP (3 : ℤ)) (consP hui (consP hvi (cstP ([] : List ℤ))))))
        (cstP (none : Option (List ℤ)))))
    (cstP (none : Option (List ℤ)))
theorem commonPhaseL_p : ComputableInPolyTime commonPhaseL encCtx (encOption encOut) := by
  have hinner : ComputableInPolyTime (fun q : Ctx × ℕ => (List.range q.1.1.1).findSome? (cpPairL q.1 q.2))
      (encPair encCtx encUnary) (encOption encOut) := by
    simp only [findSome_eq]
    have hf : ComputableInPolyTime (fun q : Ctx × ℕ =>
        (List.range q.1.1.1).find? (fun a => (cpPairL q.1 q.2 a).isSome))
        (encPair encCtx encUnary) (encOption encUnary) := by
      apply ComputableInPolyTime.findWithInput (by fun_prop)
      exact ComputableInPolyTime.optionIsSome cpPairL_poly
    exact ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.optionElimWithInput hf.tidy
      (cstP (none : Option (List ℤ))).tidy cpPairL_poly.tidy)
  unfold commonPhaseL
  simp only [findSome_eq]
  have hf : ComputableInPolyTime (fun c : Ctx =>
      (List.range c.1.1).find? (fun a => ((List.range c.1.1).findSome? (cpPairL c a)).isSome))
      encCtx (encOption encUnary) := by
    apply ComputableInPolyTime.findWithInput (by fun_prop)
    exact ComputableInPolyTime.optionIsSome hinner
  simp only [findSome_eq] at hf hinner
  exact ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.optionElimWithInput hf.tidy
    (cstP (none : Option (List ℤ))).tidy hinner.tidy)
end DNR6
theorem mcTestL_poly : ComputableInPolyTime (fun x : Ctx × List Bool => mcTestL x.1 x.2)
    (encPair encCtx encBits) encMCt := DNR6.mcTestL_p
theorem commonPhaseL_poly : ComputableInPolyTime commonPhaseL encCtx (encOption encOut) :=
  DNR6.commonPhaseL_p
theorem layerL_poly : ComputableInPolyTime
    (fun x : (Ctx × List Bool) × (ℕ × ℕ) => layerL x.1.1 x.1.2 x.2.1 x.2.2)
    (encPair (encPair encCtx encBits) (encPair encUnary encUnary)) encBits := DNR6.layerL_p
end RecGaussColoring.Main.DNR


end DNAp19

section DNAp20
set_option autoImplicit false
open Turing.MultiTapeTM
open Encoding (encRat)
namespace RecGaussColoring.Main.DNR
theorem mcTestL_poly2 {γ : Type} {enc : γ ↪ List Bool} {c : γ → Ctx} {X : γ → List Bool}
    (hc : ComputableInPolyTime c enc encCtx) (hX : ComputableInPolyTime X enc encBits) :
    ComputableInPolyTime (fun x => mcTestL (c x) (X x)) enc encMCt := by
  have h := mcTestL_poly.comp (hc.prod hX)
  exact h
attribute [fun_prop] mcTestL_poly2
section gen
abbrev LSt := (List Bool × List Bool) × Bool
abbrev encLSt : LSt ↪ List Bool := encPair (encPair encBits encBits) encBool
def lstep (g : List Bool → List Bool → RT) (t : ℕ) (s : LSt) : LSt :=
  if s.2 then
    (if (g s.1.1 s.1.2).1 = t then (((g s.1.1 s.1.2).2.2.1, (g s.1.1 s.1.2).2.2.2), true)
     else (s.1, false))
  else s
def giter (g : List Bool → List Bool → RT) (t : ℕ) (st : RT) : RT :=
  if st.1 = t then g st.2.2.1 st.2.2.2 else st
theorem loop_aux (g : List Bool → List Bool → RT) (t : ℕ)
    (hg : ∀ X Y, (g X Y).1 = t → (g X Y).2.1 = []) :
    ∀ (f : ℕ) (X Y : List Bool),
      (((lstep g t)^[f] ((X, Y), true)).2 = true ∧
        (giter g t)^[f] (t, [], X, Y) =
          (t, [], ((lstep g t)^[f] ((X, Y), true)).1.1, ((lstep g t)^[f] ((X, Y), true)).1.2)) ∨
      (((lstep g t)^[f] ((X, Y), true)).2 = false ∧
        (giter g t)^[f] (t, [], X, Y) =
          g ((lstep g t)^[f] ((X, Y), true)).1.1 ((lstep g t)^[f] ((X, Y), true)).1.2 ∧
        (g ((lstep g t)^[f] ((X, Y), true)).1.1 ((lstep g t)^[f] ((X, Y), true)).1.2).1 ≠ t) := by
  intro f
  induction f with
  | zero => intro X Y; left; simp
  | succ f ih =>
    intro X Y
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e1 : giter g t (t, [], X, Y) = g X Y := by simp [giter]
    rw [e1]
    by_cases h : (g X Y).1 = t
    · have e2 : lstep g t ((X, Y), true) = (((g X Y).2.2.1, (g X Y).2.2.2), true) := by
        simp [lstep, h]
      have e3 : g X Y = (t, [], (g X Y).2.2.1, (g X Y).2.2.2) := by
        ext <;> simp [h, hg X Y h]
      rw [e2, e3]
      exact ih _ _
    · have e2 : lstep g t ((X, Y), true) = ((X, Y), false) := by simp [lstep, h]
      have fix1 : lstep g t ((X, Y), false) = ((X, Y), false) := by simp [lstep]
      have fix2 : giter g t (g X Y) = g X Y := by simp [giter, h]
      rw [e2, Function.iterate_fixed fix1, Function.iterate_fixed fix2]
      right
      exact ⟨rfl, rfl, h⟩
theorem loop_eq (g : List Bool → List Bool → RT) (t : ℕ)
    (hg : ∀ X Y, (g X Y).1 = t → (g X Y).2.1 = []) (fl : RT) (f : ℕ) (X Y : List Bool) :
    (if ((giter g t)^[f] (t, [], X, Y)).1 = t then fl else (giter g t)^[f] (t, [], X, Y)) =
      (if ((lstep g t)^[f] ((X, Y), true)).2 then fl
       else g ((lstep g t)^[f] ((X, Y), true)).1.1 ((lstep g t)^[f] ((X, Y), true)).1.2) := by
  rcases loop_aux g t hg f X Y with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h2, h1]; simp
  · rw [h2, h1]; simp [h3]
theorem lstep_len (g : List Bool → List Bool → RT) (t N : ℕ)
    (hlen : ∀ X Y, (g X Y).1 = t →
      (g X Y).2.2.1.length ≤ max X.length N ∧ (g X Y).2.2.2.length ≤ max Y.length N)
    (s : LSt) : (encLSt (lstep g t s)).length ≤ (encLSt s).length + 6 * N := by
  unfold lstep
  by_cases h2 : s.2
  · simp only [h2, if_true]
    by_cases h : (g s.1.1 s.1.2).1 = t
    · simp only [h, if_true]
      obtain ⟨l1, l2⟩ := hlen _ _ h
      simp only [encLSt, length_encPair, encBool_apply, List.length_singleton]
      show 2 * (2 * (g s.1.1 s.1.2).2.2.1.length + 1 + (g s.1.1 s.1.2).2.2.2.length) + 1 + 1 ≤
        2 * (2 * s.1.1.length + 1 + s.1.2.length) + 1 + 1 + 6 * N
      have := le_max_iff.mp (le_refl (max s.1.1.length N))
      omega
    · simp only [h, if_false]
      simp only [encLSt, length_encPair, encBool_apply, List.length_singleton]
      omega
  · simp only [h2, Bool.false_eq_true, if_false]
    omega
theorem lstep_iter_len (g : List Bool → List Bool → RT) (t N : ℕ)
    (hlen : ∀ X Y, (g X Y).1 = t →
      (g X Y).2.2.1.length ≤ max X.length N ∧ (g X Y).2.2.2.length ≤ max Y.length N)
    (s : LSt) (hs1 : s.1.1.length ≤ N) (hs2 : s.1.2.length ≤ N) :
    ∀ f, ((lstep g t)^[f] s).1.1.length ≤ N ∧ ((lstep g t)^[f] s).1.2.length ≤ N := by
  intro f
  induction f with
  | zero => exact ⟨hs1, hs2⟩
  | succ f ih =>
    rw [Function.iterate_succ_apply']
    set s' := (lstep g t)^[f] s
    unfold lstep
    by_cases h2 : s'.2
    · simp only [h2, if_true]
      by_cases h : (g s'.1.1 s'.1.2).1 = t
      · simp only [h, if_true]
        obtain ⟨l1, l2⟩ := hlen _ _ h
        constructor
        · exact l1.trans (max_le ih.1 le_rfl)
        · exact l2.trans (max_le ih.2 le_rfl)
      · simp only [h, if_false]; exact ih
    · simp only [h2]; exact ih
end gen
theorem ofPred_length (c : Ctx) (p : ℕ → Bool) : (ofPred c p).length = c.1.1 := by
  simp [ofPred]
section coc
variable (c : Ctx)
def cocP1 (S X Y : List Bool) (s : ℕ) : Bool := memL S s && !memL X s && decide (c.2.2 ≤ degL c Y s)
def cocZ (r0 : ℕ) (Y : List Bool) (t : ℕ) : List Bool := nbSetInL c Y (nbInL c (nbL c r0) t)
def cocP2 (r0 : ℕ) (T Y : List Bool) (t : ℕ) : Bool :=
  memL T t && !memL Y t && decide (c.2.2 ≤ cardL c (cocZ c r0 Y t))
def cocStepF (r0 : ℕ) (S T X Y : List Bool) : RT :=
  if subsetL c S X then (1, [], [], [])
  else (firstInL c (cocP1 c S X Y)).elim
    ((firstInL c (cocP2 c r0 T Y)).elim (2, [], X, Y) fun t =>
      if (mcTestL c (cocZ c r0 Y t)).1 = 0 then (0, (mcTestL c (cocZ c r0 Y t)).2, [], [])
      else if (mcTestL c (cocZ c r0 Y t)).1 = 1 then (4, [], X, insertL c t Y)
      else (3, [], [], []))
    fun s =>
      if (mcTestL c (nbInL c Y s)).1 = 0 then (0, (mcTestL c (nbInL c Y s)).2, [], [])
      else if (mcTestL c (nbInL c Y s)).1 = 1 then (4, [], insertL c s X, unionL c Y (nbInL c T s))
      else (3, [], [], [])
theorem tagMatch_eq {β : Type} (m : ℕ × List ℤ) (a : List ℤ → β) (b d : β) :
    (match m.1 with
      | 0 => a m.2
      | 1 => b
      | _ => d) = (if m.1 = 0 then a m.2 else if m.1 = 1 then b else d) := by
  obtain ⟨k, out⟩ := m
  rcases k with _ | _ | k <;> simp
theorem cocStepL_eq (r0 : ℕ) (S T X Y : List Bool) :
    cocStepL c r0 S T X Y = cocStepF c r0 S T X Y := by
  unfold cocStepL cocStepF
  by_cases h : subsetL c S X
  · simp [h]
  · simp only [h, Bool.false_eq_true, if_false]
    rcases h1 : firstInL c (cocP1 c S X Y) with _ | s
    · have h1' : firstInL c (fun s => memL S s && !memL X s && decide (c.2.2 ≤ degL c Y s)) = none :=
        h1
      rw [h1']
      simp only [Option.elim]
      rcases h2 : firstInL c (cocP2 c r0 T Y) with _ | t
      · have h2' : firstInL c (fun t => memL T t && !memL Y t &&
            decide (c.2.2 ≤ cardL c (nbSetInL c Y (nbInL c (nbL c r0) t)))) = none := h2
        rw [h2']
      · have h2' : firstInL c (fun t => memL T t && !memL Y t &&
            decide (c.2.2 ≤ cardL c (nbSetInL c Y (nbInL c (nbL c r0) t)))) = some t := h2
        rw [h2']
        exact tagMatch_eq (mcTestL c (cocZ c r0 Y t)) (fun out => (0, out, [], [])) _ _
    · have h1' : firstInL c (fun s => memL S s && !memL X s && decide (c.2.2 ≤ degL c Y s)) =
          some s := h1
      rw [h1']
      exact tagMatch_eq (mcTestL c (nbInL c Y s)) (fun out => (0, out, [], [])) _ _
theorem cocStepF_cont (r0 : ℕ) (S T X Y : List Bool) (h : (cocStepF c r0 S T X Y).1 = 4) :
    (cocStepF c r0 S T X Y).2.1 = [] := by
  revert h
  unfold cocStepF
  split_ifs with h0
  · simp
  · rcases firstInL c (cocP1 c S X Y) with _ | s
    · rcases firstInL c (cocP2 c r0 T Y) with _ | t
      · simp
      · simp only [Option.elim]
        split_ifs <;> simp_all
    · simp only [Option.elim]
      split_ifs <;> simp_all
theorem cocStepF_len (r0 : ℕ) (S T X Y : List Bool) :
    (cocStepF c r0 S T X Y).2.2.1.length ≤ max X.length c.1.1 ∧
      (cocStepF c r0 S T X Y).2.2.2.length ≤ max Y.length c.1.1 := by
  unfold cocStepF
  split_ifs with h0
  · simp
  · rcases firstInL c (cocP1 c S X Y) with _ | s
    · rcases firstInL c (cocP2 c r0 T Y) with _ | t
      · simp
      · simp only [Option.elim]
        split_ifs <;> simp [insertL, ofPred_length]
    · simp only [Option.elim]
      split_ifs <;> simp [insertL, unionL, ofPred_length]
end coc
section cocpoly
variable {γ : Type} {enc : γ ↪ List Bool} {c : γ → Ctx} {r0 t : γ → ℕ} {S T X Y : γ → List Bool}
@[fun_prop] theorem cocStepF_poly (hc : ComputableInPolyTime c enc encCtx)
    (hr0 : ComputableInPolyTime r0 enc encUnary) (hS : ComputableInPolyTime S enc encBits)
    (hT : ComputableInPolyTime T enc encBits) (hX : ComputableInPolyTime X enc encBits)
    (hY : ComputableInPolyTime Y enc encBits) :
    ComputableInPolyTime (fun x => cocStepF (c x) (r0 x) (S x) (T x) (X x) (Y x)) enc encRT := by
  unfold cocStepF cocP1 cocP2 cocZ firstInL
  fun_prop
end cocpoly
end RecGaussColoring.Main.DNR


end DNAp20

section DNAp21
set_option autoImplicit false
open Turing.MultiTapeTM
open Encoding (encRat)
namespace RecGaussColoring.Main.DNR
theorem cocIterL_eq (c : Ctx) (r0 : ℕ) (S T : List Bool) :
    cocIterL c r0 S T = giter (cocStepF c r0 S T) 4 := by
  funext st
  simp only [cocIterL, giter, cocStepL_eq]
theorem cocLoopL_eq (c : Ctx) (r0 : ℕ) (S T : List Bool) (f : ℕ) (X Y : List Bool) :
    cocLoopL c r0 S T f X Y =
      (if ((lstep (cocStepF c r0 S T) 4)^[f] ((X, Y), true)).2 then (3, [], [], [])
       else cocStepF c r0 S T ((lstep (cocStepF c r0 S T) 4)^[f] ((X, Y), true)).1.1
        ((lstep (cocStepF c r0 S T) 4)^[f] ((X, Y), true)).1.2) := by
  unfold cocLoopL
  rw [cocIterL_eq]
  exact loop_eq _ 4 (cocStepF_cont c r0 S T) _ f X Y
abbrev CIn := (Ctx × ℕ) × ((List Bool × List Bool) × ℕ)
abbrev encCIn : CIn ↪ List Bool :=
  encPair (encPair encCtx encUnary) (encPair (encPair encBits encBits) encUnary)
abbrev CPar := (Ctx × ℕ) × (List Bool × List Bool)
abbrev encCPar : CPar ↪ List Bool := encPair (encPair encCtx encUnary) (encPair encBits encBits)
theorem cocPar_poly : ComputableInPolyTime (fun x : CIn => ((x.1.1, x.1.2), (x.2.1.1, x.2.1.2)))
    encCIn encCPar := by fun_prop
theorem cocCount_poly : ComputableInPolyTime (fun x : CIn => 2 * x.1.1.1.1 + 2) encCIn encUnary := by
  fun_prop
theorem cocInit_poly : ComputableInPolyTime (fun x : CIn =>
    ((nbInL x.1.1 x.2.1.1 x.2.2, nbSetInL x.1.1 x.2.1.2 (nbInL x.1.1 x.2.1.1 x.2.2)), true))
    encCIn encLSt := by fun_prop
theorem cocLstep_poly : ComputableInPolyTime (fun p : CPar × LSt =>
    lstep (cocStepF p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2) 4 p.2) (encPair encCPar encLSt) encLSt := by
  unfold lstep
  fun_prop
theorem cocGrowth_poly : ComputableInPolyTime (fun x : CIn => 6 * x.1.1.1.1) encCIn encUnary := by
  fun_prop
theorem cocIter_poly : ComputableInPolyTime
    (fun x : CIn => (lstep (cocStepF x.1.1 x.1.2 x.2.1.1 x.2.1.2) 4)^[2 * x.1.1.1.1 + 2]
      ((nbInL x.1.1 x.2.1.1 x.2.2, nbSetInL x.1.1 x.2.1.2 (nbInL x.1.1 x.2.1.1 x.2.2)), true))
    encCIn encLSt := by
  have := ComputableTidilyInPolyTime.iterateWith_of_bounded_growth
    (par := fun x : CIn => ((x.1.1, x.1.2), (x.2.1.1, x.2.1.2)))
    (step := fun p s => lstep (cocStepF p.1.1 p.1.2 p.2.1 p.2.2) 4 s)
    cocPar_poly.tidy cocCount_poly.tidy cocInit_poly.tidy cocLstep_poly.tidy cocGrowth_poly.tidy.polyBounded
    (fun x s => lstep_len _ 4 _ (fun X Y _ => cocStepF_len _ _ _ _ X Y) s)
  exact ComputableInPolyTime.of_tidy this
theorem cutOrColorL_eq (c : Ctx) (r0 : ℕ) (S T : List Bool) (t : ℕ) :
    cutOrColorL c r0 S T t =
      (if ((lstep (cocStepF c r0 S T) 4)^[2 * c.1.1 + 2]
            ((nbInL c S t, nbSetInL c T (nbInL c S t)), true)).2 then (3, [], [], [])
       else cocStepF c r0 S T ((lstep (cocStepF c r0 S T) 4)^[2 * c.1.1 + 2]
            ((nbInL c S t, nbSetInL c T (nbInL c S t)), true)).1.1
          ((lstep (cocStepF c r0 S T) 4)^[2 * c.1.1 + 2]
            ((nbInL c S t, nbSetInL c T (nbInL c S t)), true)).1.2) := by
  unfold cutOrColorL
  exact cocLoopL_eq c r0 S T _ _ _
theorem cutOrColorL_poly0 : ComputableInPolyTime
    (fun x : CIn => cutOrColorL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2) encCIn encRT := by
  have h := cocIter_poly
  have e : (fun x : CIn => cutOrColorL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2) = fun x : CIn =>
      (if ((lstep (cocStepF x.1.1 x.1.2 x.2.1.1 x.2.1.2) 4)^[2 * x.1.1.1.1 + 2]
            ((nbInL x.1.1 x.2.1.1 x.2.2, nbSetInL x.1.1 x.2.1.2 (nbInL x.1.1 x.2.1.1 x.2.2)), true)).2
        then (3, [], [], [])
       else cocStepF x.1.1 x.1.2 x.2.1.1 x.2.1.2 ((lstep (cocStepF x.1.1 x.1.2 x.2.1.1 x.2.1.2) 4)^[2 * x.1.1.1.1 + 2]
            ((nbInL x.1.1 x.2.1.1 x.2.2, nbSetInL x.1.1 x.2.1.2 (nbInL x.1.1 x.2.1.1 x.2.2)), true)).1.1
          ((lstep (cocStepF x.1.1 x.1.2 x.2.1.1 x.2.1.2) 4)^[2 * x.1.1.1.1 + 2]
            ((nbInL x.1.1 x.2.1.1 x.2.2, nbSetInL x.1.1 x.2.1.2 (nbInL x.1.1 x.2.1.1 x.2.2)), true)).1.2) := by
    funext x; exact cutOrColorL_eq _ _ _ _ _
  rw [e]
  fun_prop
@[fun_prop] theorem cutOrColorL_poly {γ : Type} {enc : γ ↪ List Bool} {c : γ → Ctx} {r0 t : γ → ℕ}
    {S T : γ → List Bool}
    (hc : ComputableInPolyTime c enc encCtx) (hr0 : ComputableInPolyTime r0 enc encUnary)
    (hS : ComputableInPolyTime S enc encBits) (hT : ComputableInPolyTime T enc encBits)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => cutOrColorL (c x) (r0 x) (S x) (T x) (t x)) enc encRT :=
  by have h := cutOrColorL_poly0.comp ((hc.prod hr0).prod ((hS.prod hT).prod ht)); exact h
theorem cutOrColorL_len (c : Ctx) (r0 : ℕ) (S T : List Bool) (t : ℕ) :
    (cutOrColorL c r0 S T t).2.2.1.length ≤ c.1.1 ∧ (cutOrColorL c r0 S T t).2.2.2.length ≤ c.1.1 := by
  rw [cutOrColorL_eq]
  have hi := lstep_iter_len (cocStepF c r0 S T) 4 c.1.1 (fun X Y _ => cocStepF_len c r0 S T X Y)
    ((nbInL c S t, nbSetInL c T (nbInL c S t)), true)
    (by simp [nbInL, ofPred_length]) (by simp [nbSetInL, ofPred_length]) (2 * c.1.1 + 2)
  split_ifs
  · simp
  · obtain ⟨l1, l2⟩ := cocStepF_len c r0 S T
      ((lstep (cocStepF c r0 S T) 4)^[2 * c.1.1 + 2] ((nbInL c S t, nbSetInL c T (nbInL c S t)), true)).1.1
      ((lstep (cocStepF c r0 S T) 4)^[2 * c.1.1 + 2] ((nbInL c S t, nbSetInL c T (nbInL c S t)), true)).1.2
    exact ⟨l1.trans (max_le hi.1 le_rfl), l2.trans (max_le hi.2 le_rfl)⟩
section inner
variable (c : Ctx)
theorem scanUL_eq (r0 : ℕ) (S T : List Bool) (l : List ℕ) :
    scanUL c r0 S T l =
      (l.find? (fun t => !decide ((cutOrColorL c r0 S T t).1 = 1))).map (cutOrColorL c r0 S T) := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [scanUL, List.find?_cons]
    by_cases h : (cutOrColorL c r0 S T t).1 = 1
    · simp [h, ih]
    · simp [h]
def memListL (S : List Bool) : List ℕ := (List.range c.1.1).filter fun x => memL S x
def monoA (S : List Bool) : ℤ := (((memListL c S).headD 0 : ℕ) : ℤ)
def monoB (S : List Bool) : ℤ := (((memListL c S).tail.headD 0 : ℕ) : ℤ)
def monoPairF (S : List Bool) : List ℤ :=
  if 2 ≤ (memListL c S).length then [3, monoA c S, monoB c S] else [0]
theorem monoPairL_eq (S : List Bool) : monoPairL c S = monoPairF c S := by
  unfold monoPairL monoPairF monoA monoB memListL
  rcases (List.range c.1.1).filter (fun x => memL S x) with _ | ⟨u, _ | ⟨v, rest⟩⟩ <;> simp
def innerBody (δ : ℚ) (r : RT) : RT :=
  if r.1 = 0 then (0, r.2.1, [], [])
  else if r.1 = 2 then
    (if (edgeCountL c r.2.2.1 r.2.2.2 : ℚ) < δ * (cardL c r.2.2.2 : ℚ) / 2 then
      (1, [], r.2.2.1, r.2.2.2) else (3, [], r.2.2.1, r.2.2.2))
  else (2, [], [], [])
def innerFind (r0 : ℕ) (δ : ℚ) (S T : List Bool) : Option ℕ :=
  ((List.range c.1.1).filter fun x => memL (highDegL c δ S T) x).find?
    (fun t => !decide ((cutOrColorL c r0 S T t).1 = 1))
def innerStepF (r0 : ℕ) (δ : ℚ) (S T : List Bool) : RT :=
  if cardL c S ≤ 1 then (2, [], [], [])
  else if cardL c (highDegL c δ S T) < c.2.2 then (2, [], [], [])
  else if (mcTestL c (highDegL c δ S T)).1 = 0 then (0, (mcTestL c (highDegL c δ S T)).2, [], [])
  else if (mcTestL c (highDegL c δ S T)).1 = 1 then
    (innerFind c r0 δ S T).elim
      (if subsetL c S (nbL c r0) then (0, monoPairF c S, [], []) else (2, [], [], []))
      (fun t => innerBody c δ (cutOrColorL c r0 S T t))
  else (2, [], [], [])
theorem innerStepL_eq (r0 : ℕ) (δ : ℚ) (S T : List Bool) :
    innerStepL c r0 δ S T = innerStepF c r0 δ S T := by
  unfold innerStepL innerStepF
  by_cases h1 : cardL c S ≤ 1
  · simp [h1]
  · simp only [h1, if_false]
    by_cases h2 : cardL c (highDegL c δ S T) < c.2.2
    · simp [h2]
    · simp only [h2, if_false]
      generalize mcTestL c (highDegL c δ S T) = m
      obtain ⟨k, out⟩ := m
      rcases k with _ | _ | k
      · simp
      · simp only [scanUL_eq, monoPairL_eq]
        unfold innerFind
        rcases List.find? (fun t => !decide ((cutOrColorL c r0 S T t).1 = 1))
          ((List.range c.1.1).filter fun x => memL (highDegL c δ S T) x) with _ | t
        · simp
        · simp [innerBody]
      · simp
theorem innerStepF_cont (r0 : ℕ) (δ : ℚ) (S T : List Bool) (h : (innerStepF c r0 δ S T).1 = 3) :
    (innerStepF c r0 δ S T).2.1 = [] := by
  revert h
  unfold innerStepF
  generalize innerFind c r0 δ S T = o
  rcases o with _ | t <;> simp only [Option.elim, innerBody] <;> split_ifs <;> simp
theorem innerStepF_len (r0 : ℕ) (δ : ℚ) (S T : List Bool) :
    (innerStepF c r0 δ S T).2.2.1.length ≤ c.1.1 ∧ (innerStepF c r0 δ S T).2.2.2.length ≤ c.1.1 := by
  unfold innerStepF
  generalize innerFind c r0 δ S T = o
  rcases o with _ | t
  · simp only [Option.elim]; split_ifs <;> simp
  · have := cutOrColorL_len c r0 S T t
    simp only [Option.elim, innerBody]
    split_ifs <;> simp [this.1, this.2]
end inner
end RecGaussColoring.Main.DNR


end DNAp21

section DNAp22
set_option autoImplicit false
open Turing.MultiTapeTM
open Encoding (encRat)
namespace RecGaussColoring.Main.DNR
section innerpoly
variable {γ : Type} {enc : γ ↪ List Bool} {c : γ → Ctx} {r0 : γ → ℕ} {δ : γ → ℚ} {S T : γ → List Bool}
theorem highDegL_poly2 (hc : ComputableInPolyTime c enc encCtx) (hδ : ComputableInPolyTime δ enc encRat)
    (hS : ComputableInPolyTime S enc encBits) (hT : ComputableInPolyTime T enc encBits) :
    ComputableInPolyTime (fun x => highDegL (c x) (δ x) (S x) (T x)) enc encBits := by
  unfold highDegL filterL ofPred
  fun_prop
attribute [fun_prop] highDegL_poly2
theorem memListL_poly (hc : ComputableInPolyTime c enc encCtx) (hS : ComputableInPolyTime S enc encBits) :
    ComputableInPolyTime (fun x => memListL (c x) (S x)) enc (encList encUnary) := by
  unfold memListL
  fun_prop
theorem monoA_poly (hc : ComputableInPolyTime c enc encCtx) (hS : ComputableInPolyTime S enc encBits) :
    ComputableInPolyTime (fun x => monoA (c x) (S x)) enc encIntBin := by
  unfold monoA
  have h0 : ComputableInPolyTime (fun x => (memListL (c x) (S x)).headD 0) enc encUnary :=
    (ComputableInPolyTime.headD 0).comp (memListL_poly hc hS)
  exact ComputableInPolyTime.intBin_natCast.comp
    ((ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.unary_to_binary).comp h0)
theorem monoB_poly (hc : ComputableInPolyTime c enc encCtx) (hS : ComputableInPolyTime S enc encBits) :
    ComputableInPolyTime (fun x => monoB (c x) (S x)) enc encIntBin := by
  unfold monoB
  have ht : ComputableInPolyTime (fun x => (memListL (c x) (S x)).tail) enc (encList encUnary) := by
    have := memListL_poly hc hS
    fun_prop
  have h0 : ComputableInPolyTime (fun x => (memListL (c x) (S x)).tail.headD 0) enc encUnary :=
    (ComputableInPolyTime.headD 0).comp ht
  exact ComputableInPolyTime.intBin_natCast.comp
    ((ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.unary_to_binary).comp h0)
attribute [fun_prop] memListL_poly monoA_poly monoB_poly
theorem monoPairF_poly (hc : ComputableInPolyTime c enc encCtx) (hS : ComputableInPolyTime S enc encBits) :
    ComputableInPolyTime (fun x => monoPairF (c x) (S x)) enc encOut := by
  unfold monoPairF
  fun_prop
attribute [fun_prop] monoPairF_poly
theorem innerBody_poly {r : γ → RT} (hc : ComputableInPolyTime c enc encCtx)
    (hδ : ComputableInPolyTime δ enc encRat) (hr : ComputableInPolyTime r enc encRT) :
    ComputableInPolyTime (fun x => innerBody (c x) (δ x) (r x)) enc encRT := by
  unfold innerBody
  fun_prop
attribute [fun_prop] innerBody_poly
theorem innerFind_poly (hc : ComputableInPolyTime c enc encCtx)
    (hr0 : ComputableInPolyTime r0 enc encUnary) (hδ : ComputableInPolyTime δ enc encRat)
    (hS : ComputableInPolyTime S enc encBits) (hT : ComputableInPolyTime T enc encBits) :
    ComputableInPolyTime (fun x => innerFind (c x) (r0 x) (δ x) (S x) (T x)) enc (encOption encUnary) := by
  unfold innerFind
  fun_prop
attribute [fun_prop] innerFind_poly
theorem innerStepF_poly (hc : ComputableInPolyTime c enc encCtx)
    (hr0 : ComputableInPolyTime r0 enc encUnary) (hδ : ComputableInPolyTime δ enc encRat)
    (hS : ComputableInPolyTime S enc encBits) (hT : ComputableInPolyTime T enc encBits) :
    ComputableInPolyTime (fun x => innerStepF (c x) (r0 x) (δ x) (S x) (T x)) enc encRT := by
  unfold innerStepF
  fun_prop
attribute [fun_prop] innerStepF_poly
end innerpoly
theorem innerIterL_eq (c : Ctx) (r0 : ℕ) (δ : ℚ) :
    innerIterL c r0 δ = giter (innerStepF c r0 δ) 3 := by
  funext st
  simp only [innerIterL, giter, innerStepL_eq]
theorem innerLoopL_eq (c : Ctx) (r0 : ℕ) (δ : ℚ) (f : ℕ) (S T : List Bool) :
    innerLoopL c r0 δ f S T =
      (if ((lstep (innerStepF c r0 δ) 3)^[f] ((S, T), true)).2 then (2, [], [], [])
       else innerStepF c r0 δ ((lstep (innerStepF c r0 δ) 3)^[f] ((S, T), true)).1.1
        ((lstep (innerStepF c r0 δ) 3)^[f] ((S, T), true)).1.2) := by
  unfold innerLoopL
  rw [innerIterL_eq]
  exact loop_eq _ 3 (innerStepF_cont c r0 δ) _ f S T
abbrev IIn := ((Ctx × ℕ) × ℚ) × (ℕ × (List Bool × List Bool))
abbrev encIIn : IIn ↪ List Bool :=
  encPair (encPair (encPair encCtx encUnary) encRat) (encPair encUnary (encPair encBits encBits))
abbrev IPar := (Ctx × ℕ) × ℚ
abbrev encIPar : IPar ↪ List Bool := encPair (encPair encCtx encUnary) encRat
theorem innerPar_poly : ComputableInPolyTime (fun x : IIn => x.1) encIIn encIPar := by fun_prop
theorem innerCount_poly : ComputableInPolyTime (fun x : IIn => x.2.1) encIIn encUnary := by fun_prop
theorem innerInit_poly : ComputableInPolyTime (fun x : IIn => ((x.2.2.1, x.2.2.2), true)) encIIn encLSt := by
  fun_prop
def lfin (t : ℕ) (s : LSt) (r : RT) : LSt :=
  if s.2 then (if r.1 = t then ((r.2.2.1, r.2.2.2), true) else (s.1, false)) else s
theorem lfin_poly (t : ℕ) :
    ComputableInPolyTime (fun q : LSt × RT => lfin t q.1 q.2) (encPair encLSt encRT) encLSt := by
  unfold lfin
  fun_prop
theorem innerStepF_par_poly : ComputableInPolyTime
    (fun p : IPar × LSt => innerStepF p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2)
    (encPair encIPar encLSt) encRT := by
  fun_prop
theorem innerLstep_poly : ComputableInPolyTime (fun p : IPar × LSt =>
    lstep (innerStepF p.1.1.1 p.1.1.2 p.1.2) 3 p.2) (encPair encIPar encLSt) encLSt := by
  have e : (fun p : IPar × LSt => lstep (innerStepF p.1.1.1 p.1.1.2 p.1.2) 3 p.2) =
      fun p => lfin 3 p.2 (innerStepF p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2) := by
    funext p; rfl
  rw [e]
  have h2 : ComputableInPolyTime (fun p : IPar × LSt => p.2) (encPair encIPar encLSt) encLSt := by
    fun_prop
  have h := (lfin_poly 3).comp (h2.prod innerStepF_par_poly)
  exact h
theorem innerGrowth_poly : ComputableInPolyTime (fun x : IIn => 6 * x.1.1.1.1.1) encIIn encUnary := by
  fun_prop
theorem innerIter_poly : ComputableInPolyTime
    (fun x : IIn => (lstep (innerStepF x.1.1.1 x.1.1.2 x.1.2) 3)^[x.2.1] ((x.2.2.1, x.2.2.2), true))
    encIIn encLSt := by
  have := ComputableTidilyInPolyTime.iterateWith_of_bounded_growth
    (par := fun x : IIn => x.1)
    (step := fun p s => lstep (innerStepF p.1.1 p.1.2 p.2) 3 s)
    innerPar_poly.tidy innerCount_poly.tidy innerInit_poly.tidy innerLstep_poly.tidy
    innerGrowth_poly.tidy.polyBounded
    (fun x s => lstep_len _ 3 _ (fun X Y _ =>
      let h := innerStepF_len x.1.1.1 x.1.1.2 x.1.2 X Y
      ⟨h.1.trans (le_max_right _ _), h.2.trans (le_max_right _ _)⟩) s)
  exact ComputableInPolyTime.of_tidy this
theorem innerLoopL_poly : ComputableInPolyTime
    (fun x : ((Ctx × ℕ) × ℚ) × (ℕ × (List Bool × List Bool)) =>
      innerLoopL x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encPair (encPair encCtx encUnary) encRat) (encPair encUnary (encPair encBits encBits))) encRT := by
  have h := innerIter_poly
  have e : (fun x : ((Ctx × ℕ) × ℚ) × (ℕ × (List Bool × List Bool)) =>
      innerLoopL x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2.1 x.2.2.2) = fun x : IIn =>
      (if ((lstep (innerStepF x.1.1.1 x.1.1.2 x.1.2) 3)^[x.2.1] ((x.2.2.1, x.2.2.2), true)).2
        then (2, [], [], [])
       else innerStepF x.1.1.1 x.1.1.2 x.1.2
        ((lstep (innerStepF x.1.1.1 x.1.1.2 x.1.2) 3)^[x.2.1] ((x.2.2.1, x.2.2.2), true)).1.1
        ((lstep (innerStepF x.1.1.1 x.1.1.2 x.1.2) 3)^[x.2.1] ((x.2.2.1, x.2.2.2), true)).1.2) := by
    funext x; exact innerLoopL_eq _ _ _ _ _ _
  rw [e]
  fun_prop
end RecGaussColoring.Main.DNR


end DNAp22

section DNAp23
set_option autoImplicit false
open Turing.MultiTapeTM
open Encoding (encRat)
namespace RecGaussColoring.Main.DNR.D8
open RecGaussColoring.Main.DNR
variable {γ : Type} {enc : γ ↪ List Bool}
theorem ctxN_poly {c : γ → Ctx} (hc : ComputableInPolyTime c enc encCtx) :
    ComputableInPolyTime (fun x => (c x).1.1) enc encUnary := by fun_prop
theorem ofPred_poly {c : γ → Ctx} {p : γ → ℕ → Bool} (hc : ComputableInPolyTime c enc encCtx)
    (hp : ComputableInPolyTime (fun q : γ × ℕ => p q.1 q.2) (encPair enc encUnary) encBool) :
    ComputableInPolyTime (fun x => ofPred (c x) (p x)) enc encBits := by
  unfold ofPred
  have hl : ComputableInPolyTime (fun x => List.range (c x).1.1) enc (encList encUnary) := by
    fun_prop
  have hm := ComputableInPolyTime.mapWithInput hl hp
  exact ComputableInPolyTime.listToBits.comp hm
theorem filterL_poly {c : γ → Ctx} {X : γ → List Bool} {p : γ → ℕ → Bool}
    (hc : ComputableInPolyTime c enc encCtx) (hX : ComputableInPolyTime X enc encBits)
    (hp : ComputableInPolyTime (fun q : γ × ℕ => p q.1 q.2) (encPair enc encUnary) encBool) :
    ComputableInPolyTime (fun x => filterL (c x) (X x) (p x)) enc encBits := by
  unfold filterL
  apply ofPred_poly hc
  have h1 : ComputableInPolyTime (fun q : γ × ℕ => memL (X q.1) q.2) (encPair enc encUnary) encBool := by
    fun_prop
  have hand := ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.bool_and
  have h := hand.comp (h1.prod hp)
  exact h
theorem bucketLoL_eq (ℓ : ℕ) : bucketLoL ℓ = ((List.range ℓ).map fun _ => (4 / 3 : ℚ)).prod := by
  simp [bucketLoL, List.map_const', List.prod_replicate]
@[fun_prop] theorem bucketLoL_poly {f : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x => bucketLoL (f x)) enc encRat := by
  simp only [bucketLoL_eq]
  have hl : ComputableInPolyTime (fun x => List.range (f x)) enc (encList encUnary) := by fun_prop
  have hk : ComputableInPolyTime (fun _ : γ × ℕ => (4 / 3 : ℚ)) (encPair enc encUnary) encRat :=
    ComputableInPolyTime.const _
  have hm := ComputableInPolyTime.mapWithInput (f := fun (_ : γ) (_ : ℕ) => (4 / 3 : ℚ)) hl hk
  exact ComputableInPolyTime.rat_prod' hm
section reg
variable {c : γ → Ctx} {S T : γ → List Bool}
theorem bucketL_poly {ℓ : γ → ℕ} (hc : ComputableInPolyTime c enc encCtx)
    (hS : ComputableInPolyTime S enc encBits) (hT : ComputableInPolyTime T enc encBits)
    (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun x => bucketL (c x) (S x) (T x) (ℓ x)) enc encBits := by
  unfold bucketL
  apply filterL_poly hc hT
  have hd : ComputableInPolyTime (fun q : γ × ℕ => ((degL (c q.1) (S q.1) q.2 : ℕ) : ℚ))
      (encPair enc encUnary) encRat := by fun_prop
  have h1 : ComputableInPolyTime (fun q : γ × ℕ => bucketLoL (ℓ q.1)) (encPair enc encUnary) encRat := by
    fun_prop
  have h2 : ComputableInPolyTime (fun q : γ × ℕ => bucketLoL (ℓ q.1 + 1)) (encPair enc encUnary) encRat := by
    fun_prop
  have hle := ComputableInPolyTime.rat_le' h1 hd
  have hlt := ComputableInPolyTime.rat_lt' hd h2
  have hand := ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.bool_and
  exact hand.comp (hle.prod hlt)
theorem avgDegL_poly (hc : ComputableInPolyTime c enc encCtx)
    (hS : ComputableInPolyTime S enc encBits) (hT : ComputableInPolyTime T enc encBits) :
    ComputableInPolyTime (fun x => avgDegL (c x) (S x) (T x)) enc encRat := by
  unfold avgDegL
  fun_prop
theorem regListL_poly (hc : ComputableInPolyTime c enc encCtx)
    (hS : ComputableInPolyTime S enc encBits) (hT : ComputableInPolyTime T enc encBits) :
    ComputableInPolyTime (fun x => regListL (c x) (S x) (T x)) enc (encList encUnary) := by
  unfold regListL
  have hl : ComputableInPolyTime (fun x => List.range (4 * (c x).1.1 + 4)) enc (encList encUnary) := by
    fun_prop
  have ha := avgDegL_poly hc hS hT
  have ht : ComputableInPolyTime (fun q : γ × ℕ => decide (avgDegL (c q.1) (S q.1) (T q.1) / 2 ≤ bucketLoL q.2))
      (encPair enc encUnary) encBool := by
    have h1 : ComputableInPolyTime (fun q : γ × ℕ => avgDegL (c q.1) (S q.1) (T q.1) / 2)
        (encPair enc encUnary) encRat :=
      ComputableInPolyTime.rat_div' (f := fun q : γ × ℕ => avgDegL (c q.1) (S q.1) (T q.1))
        (g := fun _ => (2 : ℚ)) (ha.comp (ComputableInPolyTime.fst enc encUnary))
        (ComputableInPolyTime.const _)
    have h2 : ComputableInPolyTime (fun q : γ × ℕ => bucketLoL q.2) (encPair enc encUnary) encRat := by
      fun_prop
    exact ComputableInPolyTime.rat_le' h1 h2
  exact ComputableInPolyTime.filterWithInput hl ht
theorem regListL_lt (cc : Ctx) (S T : List Bool) (ℓ : ℕ) (h : ℓ ∈ regListL cc S T) :
    ℓ < 4 * cc.1.1 + 4 := by
  unfold regListL at h
  exact List.mem_range.1 (List.mem_filter.1 h).1
theorem regBucketL_poly (hc : ComputableInPolyTime c enc encCtx)
    (hS : ComputableInPolyTime S enc encBits) (hT : ComputableInPolyTime T enc encBits) :
    ComputableInPolyTime (fun x => regBucketL (c x) (S x) (T x)) enc encUnary := by
  unfold regBucketL
  have hl := regListL_poly hc hS hT
  have hinit : ComputableInPolyTime (fun x => (regListL (c x) (S x) (T x)).headD 0) enc encUnary := by
    fun_prop
  have hstep : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ =>
      if edgeCountL (c p.1.1) (S p.1.1) (bucketL (c p.1.1) (S p.1.1) (T p.1.1) p.1.2) <
        edgeCountL (c p.1.1) (S p.1.1) (bucketL (c p.1.1) (S p.1.1) (T p.1.1) p.2) then p.2 else p.1.2)
      (encPair (encPair enc encUnary) encUnary) encUnary := by
    have hc' : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => c p.1.1) (encPair (encPair enc encUnary) encUnary) encCtx := by fun_prop
    have hS' : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => S p.1.1) (encPair (encPair enc encUnary) encUnary) encBits := by fun_prop
    have hT' : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => T p.1.1) (encPair (encPair enc encUnary) encUnary) encBits := by fun_prop
    have hb : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => p.1.2) (encPair (encPair enc encUnary) encUnary) encUnary := by fun_prop
    have hv : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => p.2) (encPair (encPair enc encUnary) encUnary) encUnary := by fun_prop
    have e1 := edgeCountL_poly hc' hS' (bucketL_poly hc' hS' hT' hb)
    have e2 := edgeCountL_poly hc' hS' (bucketL_poly hc' hS' hT' hv)
    exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_lt' e1 e2) hv hb
  have hg : ComputableInPolyTime (fun x => 4 * (c x).1.1 + 4) enc encUnary := by fun_prop
  exact ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (step := fun (x : γ) (b ℓ : ℕ) =>
      if edgeCountL (c x) (S x) (bucketL (c x) (S x) (T x) b) <
        edgeCountL (c x) (S x) (bucketL (c x) (S x) (T x) ℓ) then ℓ else b)
    hinit ⟨hl, hstep, inferInstance, inferInstance⟩ ⟨hg.polyBounded, fun x b ℓ hℓ => by
      have := regListL_lt (c x) (S x) (T x) ℓ hℓ
      simp only [encUnary_apply, List.length_replicate]
      split_ifs <;> omega⟩
theorem regDeltaL_poly (hc : ComputableInPolyTime c enc encCtx)
    (hS : ComputableInPolyTime S enc encBits) (hT : ComputableInPolyTime T enc encBits) :
    ComputableInPolyTime (fun x => regDeltaL (c x) (S x) (T x)) enc encRat := by
  unfold regDeltaL
  have hb := bucketL_poly hc hS hT (regBucketL_poly hc hS hT)
  have he := edgeCountL_poly hc hb hS
  have hcard := cardL_poly hc hS
  fun_prop
end reg
abbrev encBB : (List Bool × List Bool) ↪ List Bool := encPair encBits encBits
abbrev PPar := Ctx × (ℚ × ℚ)
abbrev encPPar : PPar ↪ List Bool := encPair encCtx (encPair encRat encRat)
theorem peelStepL_poly : ComputableInPolyTime
    (fun p : PPar × (List Bool × List Bool) => peelStepL p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair encPPar encBB) encBB := by
  unfold peelStepL
  have hc : ComputableInPolyTime (fun p : PPar × (List Bool × List Bool) => p.1.1)
      (encPair encPPar encBB) encCtx := by fun_prop
  have h1 : ComputableInPolyTime (fun p : PPar × (List Bool × List Bool) => p.2.1)
      (encPair encPPar encBB) encBits := by fun_prop
  have h2 : ComputableInPolyTime (fun p : PPar × (List Bool × List Bool) => p.2.2)
      (encPair encPPar encBB) encBits := by fun_prop
  have hp1 : ComputableInPolyTime (fun q : (PPar × (List Bool × List Bool)) × ℕ =>
      decide (q.1.1.2.1 < ((degL q.1.1.1 q.1.2.2 q.2 : ℕ) : ℚ)))
      (encPair (encPair encPPar encBB) encUnary) encBool := by
    have ha : ComputableInPolyTime (fun q : (PPar × (List Bool × List Bool)) × ℕ => q.1.1.2.1)
        (encPair (encPair encPPar encBB) encUnary) encRat := by fun_prop
    have hb : ComputableInPolyTime (fun q : (PPar × (List Bool × List Bool)) × ℕ =>
        ((degL q.1.1.1 q.1.2.2 q.2 : ℕ) : ℚ)) (encPair (encPair encPPar encBB) encUnary) encRat := by
      fun_prop
    exact ComputableInPolyTime.rat_lt' ha hb
  have hp2 : ComputableInPolyTime (fun q : (PPar × (List Bool × List Bool)) × ℕ =>
      decide (q.1.1.2.2 < ((degL q.1.1.1 q.1.2.1 q.2 : ℕ) : ℚ)))
      (encPair (encPair encPPar encBB) encUnary) encBool := by
    have ha : ComputableInPolyTime (fun q : (PPar × (List Bool × List Bool)) × ℕ => q.1.1.2.2)
        (encPair (encPair encPPar encBB) encUnary) encRat := by fun_prop
    have hb : ComputableInPolyTime (fun q : (PPar × (List Bool × List Bool)) × ℕ =>
        ((degL q.1.1.1 q.1.2.1 q.2 : ℕ) : ℚ)) (encPair (encPair encPPar encBB) encUnary) encRat := by
      fun_prop
    exact ComputableInPolyTime.rat_lt' ha hb
  exact (filterL_poly hc h1 hp1).prod (filterL_poly hc h2 hp2)
theorem ofPred_length (cc : Ctx) (p : ℕ → Bool) : (ofPred cc p).length = cc.1.1 := by
  simp [ofPred]
theorem peelStepL_length (cc : Ctx) (Δr δr : ℚ) (st : List Bool × List Bool) :
    (encBB (peelStepL cc Δr δr st)).length ≤ (encBB st).length + (3 * cc.1.1 + 1) := by
  simp only [encBB, peelStepL, filterL, length_encPair, encBits_apply, ofPred_length]
  omega
section reg2
variable {c : γ → Ctx} {S T : γ → List Bool}
theorem regPeelL_poly (hc : ComputableInPolyTime c enc encCtx)
    (hS : ComputableInPolyTime S enc encBits) (hT : ComputableInPolyTime T enc encBits) :
    ComputableInPolyTime (fun x => regPeelL (c x) (S x) (T x)) enc encBB := by
  unfold regPeelL
  have hcount : ComputableInPolyTime (fun x => 2 * (c x).1.1 + 2) enc encUnary := by fun_prop
  have hg : ComputableInPolyTime (fun x => 3 * (c x).1.1 + 1) enc encUnary := by fun_prop
  have hb := regBucketL_poly hc hS hT
  have hΔ := regDeltaL_poly hc hS hT
  have hδ : ComputableInPolyTime (fun x => bucketLoL (regBucketL (c x) (S x) (T x)) / 4) enc encRat := by
    have h := bucketLoL_poly hb
    exact ComputableInPolyTime.rat_div' (f := fun x => bucketLoL (regBucketL (c x) (S x) (T x)))
      (g := fun _ => (4 : ℚ)) h (ComputableInPolyTime.const _)
  have hpar : ComputableInPolyTime (fun x => ((c x, (regDeltaL (c x) (S x) (T x),
      bucketLoL (regBucketL (c x) (S x) (T x)) / 4)) : PPar)) enc encPPar := hc.prod (hΔ.prod hδ)
  have hinit : ComputableInPolyTime (fun x => (S x, bucketL (c x) (S x) (T x) (regBucketL (c x) (S x) (T x))))
      enc encBB := hS.prod (bucketL_poly hc hS hT hb)
  have hit := ComputableInPolyTime.iterateWith_of_bounded_growth (encIn := enc) (encState := encBB)
    (encPar := encPPar)
    (par := fun x => ((c x, (regDeltaL (c x) (S x) (T x),
      bucketLoL (regBucketL (c x) (S x) (T x)) / 4)) : PPar))
    (count := fun x => 2 * (c x).1.1 + 2)
    (init := fun x => (S x, bucketL (c x) (S x) (T x) (regBucketL (c x) (S x) (T x))))
    (step := fun (q : PPar) (st : List Bool × List Bool) => peelStepL q.1 q.2.1 q.2.2 st)
    (growth := fun x => 3 * (c x).1.1 + 1)
    hpar hcount hinit peelStepL_poly hg.polyBounded
    (fun x st => peelStepL_length (c x) _ _ st)
  exact hit
end reg2
end RecGaussColoring.Main.DNR.D8
namespace RecGaussColoring.Main.DNR
open RecGaussColoring.Main.DNR.D8
theorem regularizeL_poly : ComputableInPolyTime
    (fun x : Ctx × (List Bool × List Bool) => regularizeL x.1 x.2.1 x.2.2)
    (encPair encCtx (encPair encBits encBits)) (encPair (encPair encBits encBits) encRat) := by
  unfold regularizeL
  have hc : ComputableInPolyTime (fun x : Ctx × (List Bool × List Bool) => x.1)
      (encPair encCtx (encPair encBits encBits)) encCtx := by fun_prop
  have hS : ComputableInPolyTime (fun x : Ctx × (List Bool × List Bool) => x.2.1)
      (encPair encCtx (encPair encBits encBits)) encBits := by fun_prop
  have hT : ComputableInPolyTime (fun x : Ctx × (List Bool × List Bool) => x.2.2)
      (encPair encCtx (encPair encBits encBits)) encBits := by fun_prop
  have hb := regBucketL_poly hc hS hT
  have hδ : ComputableInPolyTime (fun x : Ctx × (List Bool × List Bool) =>
      bucketLoL (regBucketL x.1 x.2.1 x.2.2) / 4) (encPair encCtx (encPair encBits encBits)) encRat :=
    ComputableInPolyTime.rat_div' (f := fun x : Ctx × (List Bool × List Bool) =>
      bucketLoL (regBucketL x.1 x.2.1 x.2.2)) (g := fun _ => (4 : ℚ)) (bucketLoL_poly hb)
      (ComputableInPolyTime.const _)
  exact (regPeelL_poly hc hS hT).prod hδ
end RecGaussColoring.Main.DNR
namespace RecGaussColoring.Main.DNR.D8
open RecGaussColoring.Main.DNR
variable {γ : Type} {enc : γ ↪ List Bool}
section rounds
variable {c : γ → Ctx} {δ : γ → ℚ} {Sj Tj X Y : γ → List Bool}
theorem sideCutL_poly {u : γ → ℕ} (hc : ComputableInPolyTime c enc encCtx)
    (hSj : ComputableInPolyTime Sj enc encBits) (hTj : ComputableInPolyTime Tj enc encBits)
    (hX : ComputableInPolyTime X enc encBits) (hY : ComputableInPolyTime Y enc encBits)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x => sideCutL (c x) (Sj x) (Tj x) (X x) (Y x) (u x)) enc encBB := by
  unfold sideCutL
  have h1 : ComputableInPolyTime (fun x => diffL (c x) (nbInL (c x) (Sj x) (u x)) (X x)) enc encBits := by
    fun_prop
  have h2 : ComputableInPolyTime (fun x => diffL (c x) (nbSetInL (c x) (Tj x)
      (diffL (c x) (nbInL (c x) (Sj x) (u x)) (X x))) (Y x)) enc encBits := by
    fun_prop
  exact h1.prod h2
theorem sideCutL_length (cc : Ctx) (Sj Tj X Y : List Bool) (u : ℕ) :
    (encBB (sideCutL cc Sj Tj X Y u)).length = 3 * cc.1.1 + 1 := by
  simp only [encBB, sideCutL, diffL, length_encPair, encBits_apply, ofPred_length]
  omega
theorem roundCutL_poly (hc : ComputableInPolyTime c enc encCtx) (hδ : ComputableInPolyTime δ enc encRat)
    (hSj : ComputableInPolyTime Sj enc encBits) (hTj : ComputableInPolyTime Tj enc encBits)
    (hX : ComputableInPolyTime X enc encBits) (hY : ComputableInPolyTime Y enc encBits) :
    ComputableInPolyTime (fun x => roundCutL (c x) (δ x) (Sj x) (Tj x) (X x) (Y x)) enc encBB := by
  unfold roundCutL
  have hg : ComputableInPolyTime (fun x => 3 * (c x).1.1 + 1) enc encUnary := by fun_prop
  have hl : ComputableInPolyTime (fun x => List.range (c x).1.1) enc (encList encUnary) := by fun_prop
  have ht : ComputableInPolyTime (fun q : γ × ℕ => memL (Y q.1) q.2 &&
      decide (δ q.1 / 3 ≤ ((cardL (c q.1) (diffL (c q.1) (nbInL (c q.1) (Sj q.1) q.2) (X q.1)) : ℕ) : ℚ)))
      (encPair enc encUnary) encBool := by
    have hm : ComputableInPolyTime (fun q : γ × ℕ => memL (Y q.1) q.2) (encPair enc encUnary) encBool := by
      fun_prop
    have hd3 : ComputableInPolyTime (fun q : γ × ℕ => δ q.1 / 3) (encPair enc encUnary) encRat :=
      ComputableInPolyTime.rat_div' (f := fun q : γ × ℕ => δ q.1) (g := fun _ => (3 : ℚ))
        (hδ.comp (ComputableInPolyTime.fst enc encUnary)) (ComputableInPolyTime.const _)
    have hcd : ComputableInPolyTime (fun q : γ × ℕ =>
        ((cardL (c q.1) (diffL (c q.1) (nbInL (c q.1) (Sj q.1) q.2) (X q.1)) : ℕ) : ℚ))
        (encPair enc encUnary) encRat := by fun_prop
    have hle := ComputableInPolyTime.rat_le' hd3 hcd
    have hand := ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.bool_and
    exact hand.comp (hm.prod hle)
  have hfl := ComputableInPolyTime.filterWithInput (test := fun (x : γ) (u : ℕ) => memL (Y x) u &&
      decide (δ x / 3 ≤ ((cardL (c x) (diffL (c x) (nbInL (c x) (Sj x) u) (X x)) : ℕ) : ℚ))) hl ht
  have hinit : ComputableInPolyTime (fun x => (X x, Y x)) enc encBB := hX.prod hY
  have hstep : ComputableInPolyTime (fun p : (γ × (List Bool × List Bool)) × ℕ =>
      if cardL (c p.1.1) (sideCutL (c p.1.1) (Sj p.1.1) (Tj p.1.1) (X p.1.1) (Y p.1.1) p.2).2 <
        cardL (c p.1.1) p.1.2.2 then sideCutL (c p.1.1) (Sj p.1.1) (Tj p.1.1) (X p.1.1) (Y p.1.1) p.2
      else p.1.2)
      (encPair (encPair enc encBB) encUnary) encBB := by
    have hc' : ComputableInPolyTime (fun p : (γ × (List Bool × List Bool)) × ℕ => c p.1.1)
        (encPair (encPair enc encBB) encUnary) encCtx := by fun_prop
    have hSj' : ComputableInPolyTime (fun p : (γ × (List Bool × List Bool)) × ℕ => Sj p.1.1)
        (encPair (encPair enc encBB) encUnary) encBits := by fun_prop
    have hTj' : ComputableInPolyTime (fun p : (γ × (List Bool × List Bool)) × ℕ => Tj p.1.1)
        (encPair (encPair enc encBB) encUnary) encBits := by fun_prop
    have hX' : ComputableInPolyTime (fun p : (γ × (List Bool × List Bool)) × ℕ => X p.1.1)
        (encPair (encPair enc encBB) encUnary) encBits := by fun_prop
    have hY' : ComputableInPolyTime (fun p : (γ × (List Bool × List Bool)) × ℕ => Y p.1.1)
        (encPair (encPair enc encBB) encUnary) encBits := by fun_prop
    have hu' : ComputableInPolyTime (fun p : (γ × (List Bool × List Bool)) × ℕ => p.2)
        (encPair (encPair enc encBB) encUnary) encUnary := by fun_prop
    have hb : ComputableInPolyTime (fun p : (γ × (List Bool × List Bool)) × ℕ => p.1.2)
        (encPair (encPair enc encBB) encUnary) encBB := by fun_prop
    have hb2 : ComputableInPolyTime (fun p : (γ × (List Bool × List Bool)) × ℕ => p.1.2.2)
        (encPair (encPair enc encBB) encUnary) encBits := by fun_prop
    have hsc := sideCutL_poly hc' hSj' hTj' hX' hY' hu'
    have hsc2 : ComputableInPolyTime (fun p : (γ × (List Bool × List Bool)) × ℕ =>
        (sideCutL (c p.1.1) (Sj p.1.1) (Tj p.1.1) (X p.1.1) (Y p.1.1) p.2).2)
        (encPair (encPair enc encBB) encUnary) encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp hsc
    have hlt := ComputableInPolyTime.unary_lt' (cardL_poly hc' hsc2) (cardL_poly hc' hb2)
    exact ComputableInPolyTime.ite_decide hlt hsc hb
  have hit := ComputableInPolyTime.foldlWithInput_of_bounded_growth (encIn := enc) (encA := encUnary)
    (encL := encList encUnary) (encB := encBB)
    (list := fun x => (List.range (c x).1.1).filter fun u => memL (Y x) u &&
      decide (δ x / 3 ≤ ((cardL (c x) (diffL (c x) (nbInL (c x) (Sj x) u) (X x)) : ℕ) : ℚ)))
    (init := fun x => (X x, Y x))
    (step := fun (x : γ) (best : List Bool × List Bool) (u : ℕ) =>
      if cardL (c x) (sideCutL (c x) (Sj x) (Tj x) (X x) (Y x) u).2 < cardL (c x) best.2 then
        sideCutL (c x) (Sj x) (Tj x) (X x) (Y x) u else best)
    (growth := fun x => 3 * (c x).1.1 + 1)
    hinit ⟨hfl, hstep, inferInstance, inferInstance⟩ ⟨hg.polyBounded, fun x st u _ => by
      split_ifs
      · rw [sideCutL_length]; omega
      · omega⟩
  exact hit
end rounds
abbrev RIn := (Ctx × ℕ) × ((List Bool × List Bool) × ℚ)
abbrev encRIn : RIn ↪ List Bool := encPair (encPair encCtx encUnary) (encPair (encPair encBits encBits) encRat)
abbrev encRS : RS ↪ List Bool := encPair encUnary (encPair encOut (encPair encBB encRat))
theorem roundStepL_poly : ComputableInPolyTime
    (fun x : RIn => roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2) encRIn encRS := by
  unfold roundStepL
  have hc : ComputableInPolyTime (fun x : RIn => x.1.1) encRIn encCtx := by fun_prop
  have hr0 : ComputableInPolyTime (fun x : RIn => x.1.2) encRIn encUnary := by fun_prop
  have hS : ComputableInPolyTime (fun x : RIn => x.2.1.1) encRIn encBits := by fun_prop
  have hT : ComputableInPolyTime (fun x : RIn => x.2.1.2) encRIn encBits := by fun_prop
  have hδ : ComputableInPolyTime (fun x : RIn => x.2.2) encRIn encRat := by fun_prop
  have hf : ComputableInPolyTime (fun x : RIn => x.1.1.1.1 + 1) encRIn encUnary := by fun_prop
  have hin : ComputableInPolyTime (fun x : RIn => (((x.1.1, x.1.2), x.2.2), (x.1.1.1.1 + 1, (x.2.1.1, x.2.1.2))))
      encRIn (encPair (encPair (encPair encCtx encUnary) encRat) (encPair encUnary (encPair encBits encBits))) :=
    ((hc.prod hr0).prod hδ).prod (hf.prod (hS.prod hT))
  have hrA := innerLoopL_poly.comp hin
  have hr : ComputableInPolyTime (fun x : RIn => innerLoopL x.1.1 x.1.2 x.2.2 (x.1.1.1.1 + 1) x.2.1.1 x.2.1.2)
      encRIn encRT := hrA
  have htag0 := (ComputableInPolyTime.fst encUnary _).comp hr
  have htag : ComputableInPolyTime (fun x : RIn => (innerLoopL x.1.1 x.1.2 x.2.2 (x.1.1.1.1 + 1) x.2.1.1 x.2.1.2).1)
      encRIn encUnary := htag0
  have hout0 := (ComputableInPolyTime.fst encOut _).comp ((ComputableInPolyTime.snd encUnary _).comp hr)
  have hout : ComputableInPolyTime (fun x : RIn => (innerLoopL x.1.1 x.1.2 x.2.2 (x.1.1.1.1 + 1) x.2.1.1 x.2.1.2).2.1)
      encRIn encOut := hout0
  have hX0 := (ComputableInPolyTime.fst encBits encBits).comp
        ((ComputableInPolyTime.snd encOut _).comp ((ComputableInPolyTime.snd encUnary _).comp hr))
  have hX : ComputableInPolyTime (fun x : RIn => (innerLoopL x.1.1 x.1.2 x.2.2 (x.1.1.1.1 + 1) x.2.1.1 x.2.1.2).2.2.1)
      encRIn encBits := hX0
  have hY0 := (ComputableInPolyTime.snd encBits encBits).comp
        ((ComputableInPolyTime.snd encOut _).comp ((ComputableInPolyTime.snd encUnary _).comp hr))
  have hY : ComputableInPolyTime (fun x : RIn => (innerLoopL x.1.1 x.1.2 x.2.2 (x.1.1.1.1 + 1) x.2.1.1 x.2.1.2).2.2.2)
      encRIn encBits := hY0
  have hrc := roundCutL_poly hc hδ hS hT hX hY
  have hreg0 :=
    regularizeL_poly.comp (hc.prod hrc)
  have hreg : ComputableInPolyTime (fun x : RIn => regularizeL x.1.1
      (roundCutL x.1.1 x.2.2 x.2.1.1 x.2.1.2 (innerLoopL x.1.1 x.1.2 x.2.2 (x.1.1.1.1 + 1) x.2.1.1 x.2.1.2).2.2.1
        (innerLoopL x.1.1 x.1.2 x.2.2 (x.1.1.1.1 + 1) x.2.1.1 x.2.1.2).2.2.2).1
      (roundCutL x.1.1 x.2.2 x.2.1.1 x.2.1.2 (innerLoopL x.1.1 x.1.2 x.2.2 (x.1.1.1.1 + 1) x.2.1.1 x.2.1.2).2.2.1
        (innerLoopL x.1.1 x.1.2 x.2.2 (x.1.1.1.1 + 1) x.2.1.1 x.2.1.2).2.2.2).2)
      encRIn (encPair encBB encRat) := hreg0
  have heq0 := fun k : ℕ =>
    (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.decide_eq encUnary)).comp
      (htag.prod (ComputableInPolyTime.const k))
  have heq : ∀ k : ℕ, ComputableInPolyTime (fun x : RIn =>
      decide ((innerLoopL x.1.1 x.1.2 x.2.2 (x.1.1.1.1 + 1) x.2.1.1 x.2.1.2).1 = k)) encRIn encBool := heq0
  have hb0 : ComputableInPolyTime (fun x : RIn =>
      ((0, (innerLoopL x.1.1 x.1.2 x.2.2 (x.1.1.1.1 + 1) x.2.1.1 x.2.1.2).2.1, ([], []), 0) : RS))
      encRIn encRS :=
    (ComputableInPolyTime.const 0).prod (hout.prod (ComputableInPolyTime.const _))
  have hb1 : ComputableInPolyTime (fun x : RIn => ((1, [], regularizeL x.1.1
      (roundCutL x.1.1 x.2.2 x.2.1.1 x.2.1.2 (innerLoopL x.1.1 x.1.2 x.2.2 (x.1.1.1.1 + 1) x.2.1.1 x.2.1.2).2.2.1
        (innerLoopL x.1.1 x.1.2 x.2.2 (x.1.1.1.1 + 1) x.2.1.1 x.2.1.2).2.2.2).1
      (roundCutL x.1.1 x.2.2 x.2.1.1 x.2.1.2 (innerLoopL x.1.1 x.1.2 x.2.2 (x.1.1.1.1 + 1) x.2.1.1 x.2.1.2).2.2.1
        (innerLoopL x.1.1 x.1.2 x.2.2 (x.1.1.1.1 + 1) x.2.1.1 x.2.1.2).2.2.2).2) : RS))
      encRIn encRS :=
    (ComputableInPolyTime.const 1).prod ((ComputableInPolyTime.const _).prod hreg)
  have hb2 : ComputableInPolyTime (fun _ : RIn => ((2, [], ([], []), 0) : RS)) encRIn encRS :=
    ComputableInPolyTime.const _
  exact ComputableInPolyTime.ite_decide (heq 0) hb0 (ComputableInPolyTime.ite_decide (heq 1) hb1 hb2)
end RecGaussColoring.Main.DNR.D8
namespace RecGaussColoring.Main.DNR
open RecGaussColoring.Main.DNR.D8
theorem roundsL_poly (R : ℕ) : ComputableInPolyTime
    (fun x : (Ctx × ℕ) × ((List Bool × List Bool) × ℚ) => roundsL x.1.1 x.1.2 R x.2.1.1 x.2.1.2 x.2.2)
    (encPair (encPair encCtx encUnary) (encPair (encPair encBits encBits) encRat)) (encOption encOut) := by
  induction R with
  | zero =>
    have h : ComputableInPolyTime (fun _ : RIn => (none : Option (List ℤ))) encRIn (encOption encOut) :=
      ComputableInPolyTime.const _
    exact h
  | succ R ih =>
    have e : (fun x : RIn => roundsL x.1.1 x.1.2 (R + 1) x.2.1.1 x.2.1.2 x.2.2) = fun x : RIn =>
        if (roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2).1 = 0 then
          some (roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2).2.1
        else if (roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2).1 = 1 then
          roundsL x.1.1 x.1.2 R (roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2).2.2.1.1
            (roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2).2.2.1.2
            (roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2).2.2.2
        else none := by
      funext x; rw [roundsL]
    change ComputableInPolyTime (fun x : RIn => roundsL x.1.1 x.1.2 (R + 1) x.2.1.1 x.2.1.2 x.2.2)
      encRIn (encOption encOut)
    rw [e]
    have hs := roundStepL_poly
    have htag0 := (ComputableInPolyTime.fst encUnary _).comp hs
    have htag : ComputableInPolyTime (fun x : RIn => (roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2).1)
        encRIn encUnary := htag0
    have hrest0 := (ComputableInPolyTime.snd encUnary _).comp hs
    have hrest : ComputableInPolyTime (fun x : RIn => (roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2).2)
        encRIn (encPair encOut (encPair encBB encRat)) := hrest0
    have hout0 := (ComputableInPolyTime.fst encOut _).comp hrest
    have hout : ComputableInPolyTime (fun x : RIn => (roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2).2.1)
        encRIn encOut := hout0
    have hnext0 := (ComputableInPolyTime.snd encOut _).comp hrest
    have hnext : ComputableInPolyTime (fun x : RIn => (roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2).2.2)
        encRIn (encPair encBB encRat) := hnext0
    have hcr : ComputableInPolyTime (fun x : RIn => x.1) encRIn (encPair encCtx encUnary) := by fun_prop
    have hin : ComputableInPolyTime (fun x : RIn => ((x.1, (roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2).2.2) : RIn))
        encRIn encRIn := hcr.prod hnext
    have hrec0 :=
      ih.comp hin
    have hrec : ComputableInPolyTime (fun x : RIn =>
        roundsL x.1.1 x.1.2 R (roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2).2.2.1.1
          (roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2).2.2.1.2
          (roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2).2.2.2) encRIn (encOption encOut) := hrec0
    have heq0 := fun k : ℕ =>
      (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.decide_eq encUnary)).comp
        (htag.prod (ComputableInPolyTime.const k))
    have heq : ∀ k : ℕ, ComputableInPolyTime (fun x : RIn =>
        decide ((roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2).1 = k)) encRIn encBool := heq0
    have hsome0 :=
      (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.optionSome encOut)).comp hout
    have hsome : ComputableInPolyTime (fun x : RIn => some (roundStepL x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2).2.1)
        encRIn (encOption encOut) := hsome0
    have hnone : ComputableInPolyTime (fun _ : RIn => (none : Option (List ℤ))) encRIn (encOption encOut) :=
      ComputableInPolyTime.const _
    exact ComputableInPolyTime.ite_decide (heq 0) hsome (ComputableInPolyTime.ite_decide (heq 1) hrec hnone)
end RecGaussColoring.Main.DNR


end DNAp23

section DNAp24
set_option autoImplicit false
open Turing.MultiTapeTM
open Encoding (encRat)
namespace RecGaussColoring.Main.DNR
namespace DNR9
section wrappers
variable {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encIn : γ ↪ List Bool}
theorem findSome?_eq (l : List α) (f : α → Option β) :
    l.findSome? f = (l.find? (fun a => (f a).isSome)).elim none f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a with
    | none => simp [h, ih]
    | some b => simp [h]
theorem findSomeWI {f : γ → α → Option β} {list : γ → List α}
    (hl : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encPair encIn encA) (encOption encB)) :
    ComputableInPolyTime (fun x => (list x).findSome? (f x)) encIn (encOption encB) := by
  have e : (fun x => (list x).findSome? (f x)) =
      fun x => ((list x).find? (fun a => (f x a).isSome)).elim none (f x) := by
    funext x; exact findSome?_eq _ _
  rw [e]
  have hfind : ComputableInPolyTime (fun x => (list x).find? (fun a => (f x a).isSome)) encIn
      (encOption encA) :=
    ComputableInPolyTime.findWithInput hl (ComputableInPolyTime.optionIsSome hf)
  exact ComputableInPolyTime.optionElimWithInput hfind (ComputableInPolyTime.const none) hf
theorem iterWI {count : γ → ℕ} {init : γ → β} {step : γ → β → β}
    (hc : ComputableInPolyTime count encIn encUnary) (hi : ComputableInPolyTime init encIn encB)
    (hs : ComputableInPolyTime (fun p : γ × β => step p.1 p.2) (encPair encIn encB) encB)
    (growth : γ → ℕ) (hg : PolyBounded (fun x => (encIn x).length) growth)
    (hb : ∀ x s, (encB (step x s)).length ≤ (encB s).length + growth x) :
    ComputableInPolyTime (fun x => (step x)^[count x] (init x)) encIn encB :=
  ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.iterateWithInput_of_bounded_growth
    hc.tidy hi.tidy hs.tidy ⟨hg, hb⟩)
theorem foldlWI {list : γ → List α} {init : γ → β} {step : γ → β → α → β}
    (hl : ComputableInPolyTime list encIn (encList encA)) (hi : ComputableInPolyTime init encIn encB)
    (hs : ComputableInPolyTime (fun p : (γ × β) × α => step p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encB) encA) encB)
    (growth : γ → ℕ) (hg : PolyBounded (fun x => (encIn x).length) growth)
    (hb : ∀ x s v, v ∈ list x → (encB (step x s v)).length ≤ (encB s).length + growth x) :
    ComputableInPolyTime (fun x => (list x).foldl (step x) (init x)) encIn encB :=
  ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encA) (encL := encList encA) hi.tidy ⟨hl.tidy, hs.tidy, inferInstance, inferInstance⟩
    ⟨hg, hb⟩)
theorem ofPredWI {c : γ → Ctx} {p : γ → ℕ → Bool} (hc : ComputableInPolyTime c encIn encCtx)
    (hp : ComputableInPolyTime (fun q : γ × ℕ => p q.1 q.2) (encPair encIn encUnary) encBool) :
    ComputableInPolyTime (fun x => ofPred (c x) (p x)) encIn encBits := by
  unfold ofPred
  have hr : ComputableInPolyTime (fun x => List.range (c x).1.1) encIn (encList encUnary) := by
    fun_prop
  have hm : ComputableInPolyTime (fun x => (List.range (c x).1.1).map (p x)) encIn
      (encList encBool) := ComputableInPolyTime.mapWithInput hr hp
  exact ComputableInPolyTime.listToBits.comp hm
theorem filterLWI {c : γ → Ctx} {X : γ → List Bool} {p : γ → ℕ → Bool}
    (hc : ComputableInPolyTime c encIn encCtx) (hX : ComputableInPolyTime X encIn encBits)
    (hp : ComputableInPolyTime (fun q : γ × ℕ => p q.1 q.2) (encPair encIn encUnary) encBool) :
    ComputableInPolyTime (fun x => filterL (c x) (X x) (p x)) encIn encBits := by
  unfold filterL
  refine ofPredWI hc ?_
  have h1 : ComputableInPolyTime (fun q : γ × ℕ => memL (X q.1) q.2) (encPair encIn encUnary)
      encBool := by fun_prop
  fun_prop
theorem firstInLWI {c : γ → Ctx} {p : γ → ℕ → Bool} (hc : ComputableInPolyTime c encIn encCtx)
    (hp : ComputableInPolyTime (fun q : γ × ℕ => p q.1 q.2) (encPair encIn encUnary) encBool) :
    ComputableInPolyTime (fun x => firstInL (c x) (p x)) encIn (encOption encUnary) := by
  unfold firstInL
  have hr : ComputableInPolyTime (fun x => List.range (c x).1.1) encIn (encList encUnary) := by
    fun_prop
  exact ComputableInPolyTime.findWithInput hr hp
@[fun_prop] theorem layerL_poly' {c : γ → Ctx} {W : γ → List Bool} {v i : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encCtx) (hW : ComputableInPolyTime W encIn encBits)
    (hv : ComputableInPolyTime v encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => layerL (c x) (W x) (v x) (i x)) encIn encBits := by
  have hg : ComputableInPolyTime (fun x => ((c x, W x), (v x, i x))) encIn
      (encPair (encPair encCtx encBits) (encPair encUnary encUnary)) := by fun_prop
  have h := layerL_poly.comp hg
  exact h
theorem regularizeL_poly' {c : γ → Ctx} {S T : γ → List Bool}
    (hc : ComputableInPolyTime c encIn encCtx) (hS : ComputableInPolyTime S encIn encBits)
    (hT : ComputableInPolyTime T encIn encBits) :
    ComputableInPolyTime (fun x => regularizeL (c x) (S x) (T x)) encIn
      (encPair (encPair encBits encBits) encRat) := by
  have hg : ComputableInPolyTime (fun x => (c x, (S x, T x))) encIn
      (encPair encCtx (encPair encBits encBits)) := by fun_prop
  have h := regularizeL_poly.comp hg
  exact h
theorem roundsL_poly' (R : ℕ) {c : γ → Ctx} {r : γ → ℕ} {S T : γ → List Bool} {δ : γ → ℚ}
    (hc : ComputableInPolyTime c encIn encCtx) (hr : ComputableInPolyTime r encIn encUnary)
    (hS : ComputableInPolyTime S encIn encBits) (hT : ComputableInPolyTime T encIn encBits)
    (hδ : ComputableInPolyTime δ encIn encRat) :
    ComputableInPolyTime (fun x => roundsL (c x) (r x) R (S x) (T x) (δ x)) encIn
      (encOption encOut) := by
  have hg : ComputableInPolyTime (fun x => ((c x, r x), ((S x, T x), δ x))) encIn
      (encPair (encPair encCtx encUnary) (encPair (encPair encBits encBits) encRat)) := by fun_prop
  have h := (roundsL_poly R).comp hg
  exact h
end wrappers
theorem length_ofPred (c : Ctx) (p : ℕ → Bool) : (ofPred c p).length = c.1.1 := by
  simp [ofPred]
theorem ctx_n_le (c : Ctx) : c.1.1 ≤ (encCtx c).length := by
  simp only [encCtx, length_encPair, encUnary_apply, List.length_replicate]; omega
theorem irootL_poly (Q : ℕ) {γ : Type} {encIn : γ ↪ List Bool} {x : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun g => irootL (x g) Q) encIn encUnary := by
  unfold irootL
  have hl : ComputableInPolyTime (fun g => List.range (x g + 1)) encIn (encList encUnary) := by
    fun_prop
  have hs : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => if p.2 ^ Q ≤ x p.1.1 then p.2 else p.1.2)
      (encPair (encPair encIn encUnary) encUnary) encUnary := by fun_prop
  refine foldlWI hl (ComputableInPolyTime.const 0) hs x (ComputableInPolyTime.polyBounded hx) ?_
  intro g s v hv
  have hv := List.mem_range.1 hv
  simp only [encUnary_apply, List.length_replicate]
  split_ifs <;> omega
theorem mkCtx_poly (p : PrmT) : ComputableInPolyTime (fun x : ℕ × List Bool => mkCtx p x.1 x.2)
    (encPair encUnary encBits) encCtx := by
  unfold mkCtx
  have h1 : ComputableInPolyTime (fun x : ℕ × List Bool => x.1 ^ p.2.1) (encPair encUnary encBits)
      encUnary := by fun_prop
  have h2 : ComputableInPolyTime (fun x : ℕ × List Bool => x.1 ^ p.2.2.1) (encPair encUnary encBits)
      encUnary := by fun_prop
  have h3 := irootL_poly p.1 h1
  have h4 := irootL_poly p.1 h2
  fun_prop
section approx
variable {γ : Type} {encIn : γ ↪ List Bool} {c : γ → Ctx} {W : γ → List Bool}
theorem parentOfL_poly {v i x : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encCtx) (hW : ComputableInPolyTime W encIn encBits)
    (hv : ComputableInPolyTime v encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun g => parentOfL (c g) (W g) (v g) (i g) (x g)) encIn encUnary := by
  unfold parentOfL
  have hp : ComputableInPolyTime (fun q : γ × ℕ =>
      memL (layerL (c q.1) (W q.1) (v q.1) (i q.1)) q.2 && adjL (c q.1) (x q.1) q.2)
      (encPair encIn encUnary) encBool := by fun_prop
  have hf := firstInLWI (p := fun g y => memL (layerL (c g) (W g) (v g) (i g)) y && adjL (c g) (x g) y)
    hc hp
  exact ComputableInPolyTime.optionGetDWithInput hf hx
theorem parentOfL_le (c : Ctx) (W : List Bool) (v i x : ℕ) : parentOfL c W v i x ≤ x + c.1.1 := by
  unfold parentOfL firstInL
  cases h : (List.range c.1.1).find? (fun y => memL (layerL c W v i) y && adjL c x y) with
  | none => simp
  | some y =>
    have := List.mem_range.1 (List.mem_of_find?_eq_some h)
    simp; omega
theorem ancL_eq_foldl (c : Ctx) (W : List Bool) (v i x k : ℕ) :
    ancL c W v i x k = (List.range k).foldl (fun y t => parentOfL c W v (i - (t + 1)) y) x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, ← ih]; rfl
theorem ancL_poly {v i x k : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encCtx) (hW : ComputableInPolyTime W encIn encBits)
    (hv : ComputableInPolyTime v encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (hx : ComputableInPolyTime x encIn encUnary) (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun g => ancL (c g) (W g) (v g) (i g) (x g) (k g)) encIn encUnary := by
  simp only [ancL_eq_foldl]
  have hl : ComputableInPolyTime (fun g => List.range (k g)) encIn (encList encUnary) := by fun_prop
  have hs : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ =>
      parentOfL (c p.1.1) (W p.1.1) (v p.1.1) (i p.1.1 - (p.2 + 1)) p.1.2)
      (encPair (encPair encIn encUnary) encUnary) encUnary :=
    parentOfL_poly (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  refine foldlWI hl hx hs (fun g => (c g).1.1) ?_ ?_
  · exact ComputableInPolyTime.polyBounded (by fun_prop)
  · intro g s t _
    have := parentOfL_le (c g) (W g) (v g) (i g - (t + 1)) s
    simp only [encUnary_apply, List.length_replicate]
    omega
theorem meetL_poly {v i a b : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encCtx) (hW : ComputableInPolyTime W encIn encBits)
    (hv : ComputableInPolyTime v encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary) (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun g => meetL (c g) (W g) (v g) (i g) (a g) (b g)) encIn encUnary := by
  unfold meetL
  have hl : ComputableInPolyTime (fun g => List.range (i g + 1)) encIn (encList encUnary) := by
    fun_prop
  have hA : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ =>
      ancL (c p.1.1) (W p.1.1) (v p.1.1) (i p.1.1) (a p.1.1) (i p.1.1 - p.2))
      (encPair (encPair encIn encUnary) encUnary) encUnary :=
    ancL_poly (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hB : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ =>
      ancL (c p.1.1) (W p.1.1) (v p.1.1) (i p.1.1) (b p.1.1) (i p.1.1 - p.2))
      (encPair (encPair encIn encUnary) encUnary) encUnary :=
    ancL_poly (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hs : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ =>
      if ancL (c p.1.1) (W p.1.1) (v p.1.1) (i p.1.1) (a p.1.1) (i p.1.1 - p.2) =
        ancL (c p.1.1) (W p.1.1) (v p.1.1) (i p.1.1) (b p.1.1) (i p.1.1 - p.2) then p.2 else p.1.2)
      (encPair (encPair encIn encUnary) encUnary) encUnary := by
    have hd := ComputableInPolyTime.decide_eq' hA hB
    fun_prop
  refine foldlWI hl (ComputableInPolyTime.const 0) hs i (ComputableInPolyTime.polyBounded hi) ?_
  intro g s h hh
  have := List.mem_range.1 hh
  simp only [encUnary_apply, List.length_replicate]
  split_ifs <;> omega
theorem oddCycleL_poly {v i a b : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encCtx) (hW : ComputableInPolyTime W encIn encBits)
    (hv : ComputableInPolyTime v encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary) (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun g => oddCycleL (c g) (W g) (v g) (i g) (a g) (b g)) encIn encBits := by
  unfold oddCycleL
  refine ofPredWI hc ?_
  have hm : ComputableInPolyTime (fun q : γ × ℕ => meetL (c q.1) (W q.1) (v q.1) (i q.1) (a q.1) (b q.1))
      (encPair encIn encUnary) encUnary :=
    meetL_poly (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hl : ComputableInPolyTime (fun q : γ × ℕ =>
      List.range (i q.1 - meetL (c q.1) (W q.1) (v q.1) (i q.1) (a q.1) (b q.1) + 1))
      (encPair encIn encUnary) (encList encUnary) := by fun_prop
  have hA : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ =>
      ancL (c p.1.1) (W p.1.1) (v p.1.1) (i p.1.1) (a p.1.1) p.2)
      (encPair (encPair encIn encUnary) encUnary) encUnary :=
    ancL_poly (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hB : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ =>
      ancL (c p.1.1) (W p.1.1) (v p.1.1) (i p.1.1) (b p.1.1) p.2)
      (encPair (encPair encIn encUnary) encUnary) encUnary :=
    ancL_poly (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have ht : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ =>
      (ancL (c p.1.1) (W p.1.1) (v p.1.1) (i p.1.1) (a p.1.1) p.2 == p.1.2 ||
        ancL (c p.1.1) (W p.1.1) (v p.1.1) (i p.1.1) (b p.1.1) p.2 == p.1.2))
      (encPair (encPair encIn encUnary) encUnary) encBool := by
    have h1 := ComputableInPolyTime.beq hA (by fun_prop : ComputableInPolyTime
      (fun p : (γ × ℕ) × ℕ => p.1.2) (encPair (encPair encIn encUnary) encUnary) encUnary)
    have h2 := ComputableInPolyTime.beq hB (by fun_prop : ComputableInPolyTime
      (fun p : (γ × ℕ) × ℕ => p.1.2) (encPair (encPair encIn encUnary) encUnary) encUnary)
    fun_prop
  exact ComputableInPolyTime.anyWithInput hl ht
theorem altLayersL_poly {v i : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encCtx) (hW : ComputableInPolyTime W encIn encBits)
    (hv : ComputableInPolyTime v encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun g => altLayersL (c g) (W g) (v g) (i g)) encIn encBits := by
  unfold altLayersL
  refine ofPredWI hc ?_
  have hl : ComputableInPolyTime (fun q : γ × ℕ => List.range (i q.1 + 1))
      (encPair encIn encUnary) (encList encUnary) := by fun_prop
  have hm1 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => p.2 % 2)
      (encPair (encPair encIn encUnary) encUnary) encUnary := by fun_prop
  have hm2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => i p.1.1 % 2)
      (encPair (encPair encIn encUnary) encUnary) encUnary := by fun_prop
  have hq := ComputableInPolyTime.beq hm1 hm2
  have hlm : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ =>
      memL (layerL (c p.1.1) (W p.1.1) (v p.1.1) p.2) p.1.2)
      (encPair (encPair encIn encUnary) encUnary) encBool := by
    have hL : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => layerL (c p.1.1) (W p.1.1) (v p.1.1) p.2)
        (encPair (encPair encIn encUnary) encUnary) encBits :=
      layerL_poly' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    fun_prop
  have ht : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ =>
      (p.2 % 2 == i p.1.1 % 2 && memL (layerL (c p.1.1) (W p.1.1) (v p.1.1) p.2) p.1.2))
      (encPair (encPair encIn encUnary) encUnary) encBool := by fun_prop
  exact ComputableInPolyTime.anyWithInput hl ht
theorem bestLayerL_poly (l : ℕ) {v : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encCtx) (hW : ComputableInPolyTime W encIn encBits)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun g => bestLayerL (c g) (W g) (v g) l) encIn encUnary := by
  unfold bestLayerL
  have hl : ComputableInPolyTime (fun _ : γ => List.range (l + 1)) encIn (encList encUnary) :=
    ComputableInPolyTime.const _
  have hAi : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => altLayersL (c p.1.1) (W p.1.1) (v p.1.1) p.2)
      (encPair (encPair encIn encUnary) encUnary) encBits :=
    altLayersL_poly (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hAb : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => altLayersL (c p.1.1) (W p.1.1) (v p.1.1) p.1.2)
      (encPair (encPair encIn encUnary) encUnary) encBits :=
    altLayersL_poly (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hs : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ =>
      if cardL (c p.1.1) (nbSetInL (c p.1.1) (W p.1.1) (altLayersL (c p.1.1) (W p.1.1) (v p.1.1) p.2)) *
          cardL (c p.1.1) (altLayersL (c p.1.1) (W p.1.1) (v p.1.1) p.1.2) <
        cardL (c p.1.1) (nbSetInL (c p.1.1) (W p.1.1) (altLayersL (c p.1.1) (W p.1.1) (v p.1.1) p.1.2)) *
          cardL (c p.1.1) (altLayersL (c p.1.1) (W p.1.1) (v p.1.1) p.2) then p.2 else p.1.2)
      (encPair (encPair encIn encUnary) encUnary) encUnary := by fun_prop
  refine foldlWI hl (ComputableInPolyTime.const 0) hs (fun _ => l) (PolyBounded.const l) ?_
  intro g s t ht
  have := List.mem_range.1 ht
  simp only [encUnary_apply, List.length_replicate]
  split_ifs <;> omega
theorem intraEdgeL_poly (l : ℕ) {v : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encCtx) (hW : ComputableInPolyTime W encIn encBits)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun g => intraEdgeL (c g) (W g) (v g) l) encIn
      (encOption (encPair encUnary (encPair encUnary encUnary))) := by
  unfold intraEdgeL
  have h3 : ComputableInPolyTime (fun p : ((γ × ℕ) × ℕ) × ℕ =>
      if (memL (layerL (c p.1.1.1) (W p.1.1.1) (v p.1.1.1) p.1.1.2) p.1.2 &&
          memL (layerL (c p.1.1.1) (W p.1.1.1) (v p.1.1.1) p.1.1.2) p.2 &&
          adjL (c p.1.1.1) p.1.2 p.2) = true then some (p.1.1.2, p.1.2, p.2) else none)
      (encPair (encPair (encPair encIn encUnary) encUnary) encUnary)
      (encOption (encPair encUnary (encPair encUnary encUnary))) := by fun_prop
  have h2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ =>
      (List.range (c p.1.1).1.1).findSome? fun b =>
        if (memL (layerL (c p.1.1) (W p.1.1) (v p.1.1) p.1.2) p.2 &&
          memL (layerL (c p.1.1) (W p.1.1) (v p.1.1) p.1.2) b &&
          adjL (c p.1.1) p.2 b) = true then some (p.1.2, p.2, b) else none)
      (encPair (encPair encIn encUnary) encUnary)
      (encOption (encPair encUnary (encPair encUnary encUnary))) :=
    findSomeWI (by fun_prop) h3
  have h1 : ComputableInPolyTime (fun p : γ × ℕ =>
      (List.range (c p.1).1.1).findSome? fun a => (List.range (c p.1).1.1).findSome? fun b =>
        if (memL (layerL (c p.1) (W p.1) (v p.1) p.2) a &&
          memL (layerL (c p.1) (W p.1) (v p.1) p.2) b &&
          adjL (c p.1) a b) = true then some (p.2, a, b) else none)
      (encPair encIn encUnary)
      (encOption (encPair encUnary (encPair encUnary encUnary))) :=
    findSomeWI (by fun_prop) h2
  exact findSomeWI (ComputableInPolyTime.const _) h1
theorem isStepL_eq (c : Ctx) (l : ℕ) (p : List Bool × List Bool × List Bool) :
    isStepL c l p = if nonemptyL c p.1 = true then
      (intraEdgeL c p.1 (minL c p.1) l).elim
        (diffL c p.1 (unionL c (altLayersL c p.1 (minL c p.1) (bestLayerL c p.1 (minL c p.1) l))
          (nbSetInL c p.1 (altLayersL c p.1 (minL c p.1) (bestLayerL c p.1 (minL c p.1) l)))),
          unionL c p.2.1 (altLayersL c p.1 (minL c p.1) (bestLayerL c p.1 (minL c p.1) l)), p.2.2)
        (fun e => (diffL c p.1 (oddCycleL c p.1 (minL c p.1) e.1 e.2.1 e.2.2), p.2.1,
          unionL c p.2.2 (oddCycleL c p.1 (minL c p.1) e.1 e.2.1 e.2.2)))
    else p := by
  unfold isStepL
  split_ifs
  · cases intraEdgeL c p.1 (minL c p.1) l <;> rfl
  · rfl
abbrev encSt : (List Bool × List Bool × List Bool) ↪ List Bool := encPair encBits (encPair encBits encBits)
theorem isStepL_poly (l : ℕ) : ComputableInPolyTime
    (fun q : Ctx × (List Bool × List Bool × List Bool) => isStepL q.1 l q.2)
    (encPair encCtx encSt) encSt := by
  simp only [isStepL_eq]
  have hc : ComputableInPolyTime (fun q : Ctx × (List Bool × List Bool × List Bool) => q.1)
      (encPair encCtx encSt) encCtx := by fun_prop
  have hV : ComputableInPolyTime (fun q : Ctx × (List Bool × List Bool × List Bool) => q.2.1)
      (encPair encCtx encSt) encBits := by fun_prop
  have hmin : ComputableInPolyTime (fun q : Ctx × (List Bool × List Bool × List Bool) =>
      minL q.1 q.2.1) (encPair encCtx encSt) encUnary := by fun_prop
  have hbest := bestLayerL_poly l hc hV hmin
  have halt := altLayersL_poly hc hV hmin hbest
  have hie := intraEdgeL_poly l hc hV hmin
  have hfb : ComputableInPolyTime (fun q : Ctx × (List Bool × List Bool × List Bool) =>
      (diffL q.1 q.2.1 (unionL q.1 (altLayersL q.1 q.2.1 (minL q.1 q.2.1) (bestLayerL q.1 q.2.1 (minL q.1 q.2.1) l))
          (nbSetInL q.1 q.2.1 (altLayersL q.1 q.2.1 (minL q.1 q.2.1) (bestLayerL q.1 q.2.1 (minL q.1 q.2.1) l)))),
        unionL q.1 q.2.2.1 (altLayersL q.1 q.2.1 (minL q.1 q.2.1) (bestLayerL q.1 q.2.1 (minL q.1 q.2.1) l)),
        q.2.2.2)) (encPair encCtx encSt) encSt := by fun_prop
  have hodd : ComputableInPolyTime (fun r : (Ctx × (List Bool × List Bool × List Bool)) × (ℕ × ℕ × ℕ) =>
      oddCycleL r.1.1 r.1.2.1 (minL r.1.1 r.1.2.1) r.2.1 r.2.2.1 r.2.2.2)
      (encPair (encPair encCtx encSt) (encPair encUnary (encPair encUnary encUnary))) encBits :=
    oddCycleL_poly (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hbody : ComputableInPolyTime (fun r : (Ctx × (List Bool × List Bool × List Bool)) × (ℕ × ℕ × ℕ) =>
      (diffL r.1.1 r.1.2.1 (oddCycleL r.1.1 r.1.2.1 (minL r.1.1 r.1.2.1) r.2.1 r.2.2.1 r.2.2.2), r.1.2.2.1,
        unionL r.1.1 r.1.2.2.2 (oddCycleL r.1.1 r.1.2.1 (minL r.1.1 r.1.2.1) r.2.1 r.2.2.1 r.2.2.2)))
      (encPair (encPair encCtx encSt) (encPair encUnary (encPair encUnary encUnary))) encSt := by
    fun_prop
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun (r : Ctx × (List Bool × List Bool × List Bool)) (e : ℕ × ℕ × ℕ) =>
      (diffL r.1 r.2.1 (oddCycleL r.1 r.2.1 (minL r.1 r.2.1) e.1 e.2.1 e.2.2), r.2.2.1,
        unionL r.1 r.2.2.2 (oddCycleL r.1 r.2.1 (minL r.1 r.2.1) e.1 e.2.1 e.2.2))) hie hfb hbody
  have hne : ComputableInPolyTime (fun q : Ctx × (List Bool × List Bool × List Bool) =>
      nonemptyL q.1 q.2.1) (encPair encCtx encSt) encBool := by fun_prop
  have hid : ComputableInPolyTime (fun q : Ctx × (List Bool × List Bool × List Bool) => q.2)
      (encPair encCtx encSt) encSt := by fun_prop
  exact ComputableInPolyTime.ite' hne helim hid
theorem isStepL_len (c : Ctx) (l : ℕ) (p : List Bool × List Bool × List Bool) :
    (encSt (isStepL c l p)).length ≤ (encSt p).length + 5 * c.1.1 := by
  rw [isStepL_eq]
  split_ifs
  · cases intraEdgeL c p.1 (minL c p.1) l with
    | none =>
      simp only [Option.elim, encSt, length_encPair, encBits_apply, diffL, unionL, length_ofPred]
      omega
    | some e =>
      simp only [Option.elim, encSt, length_encPair, encBits_apply, diffL, unionL, length_ofPred]
      omega
  · omega
theorem approxISL_poly (l : ℕ) : ComputableInPolyTime
    (fun q : Ctx × List Bool => approxISL q.1 l q.2) (encPair encCtx encBits) encBits := by
  unfold approxISL
  have hcount : ComputableInPolyTime (fun q : Ctx × List Bool => cardL q.1 q.2 + 1)
      (encPair encCtx encBits) encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun q : Ctx × List Bool => (q.2, emptyL q.1, emptyL q.1))
      (encPair encCtx encBits) encSt := by fun_prop
  have hg0 : ComputableInPolyTime (fun p : (Ctx × List Bool) × (List Bool × List Bool × List Bool) =>
      (p.1.1, p.2)) (encPair (encPair encCtx encBits) encSt) (encPair encCtx encSt) := by fun_prop
  have hstep0 := (isStepL_poly l).comp hg0
  have hstep : ComputableInPolyTime (fun p : (Ctx × List Bool) × (List Bool × List Bool × List Bool) =>
      isStepL p.1.1 l p.2) (encPair (encPair encCtx encBits) encSt) encSt := hstep0
  have hit := iterWI (step := fun (q : Ctx × List Bool) st => isStepL q.1 l st) hcount hinit hstep
    (fun q => 5 * q.1.1.1) ?_ (fun q st => isStepL_len q.1 l st)
  · have : ComputableInPolyTime (fun s : List Bool × List Bool × List Bool => s.2.1) encSt encBits := by
      fun_prop
    have h := this.comp hit
    exact h
  · exact PolyBounded.of_forall_le 5 1 (fun q => by
      have := ctx_n_le q.1
      simp only [length_encPair, pow_one] at *
      omega)
end approx
theorem binLoL_poly (m : ℕ) {γ : Type} {encIn : γ ↪ List Bool} {i : γ → ℕ}
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun g => binLoL m (i g)) encIn encRat := by
  have e : (fun g => binLoL m (i g)) = fun g => (List.replicate (i g) (1 + 1 / (m : ℚ))).prod := by
    funext g; simp [binLoL, List.prod_replicate]
  rw [e]
  have hr : ComputableInPolyTime (fun g => List.replicate (i g) (1 + 1 / (m : ℚ))) encIn
      (encList encRat) := ComputableInPolyTime.replicate hi (ComputableInPolyTime.const _)
  exact ComputableInPolyTime.rat_prod' hr
theorem inBinL_poly (m : ℕ) {γ : Type} {encIn : γ ↪ List Bool} {i d : γ → ℕ}
    (hi : ComputableInPolyTime i encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun g => inBinL m (i g) (d g)) encIn encBool := by
  unfold inBinL
  have h1 := binLoL_poly m hi
  have h2 := binLoL_poly m (by fun_prop : ComputableInPolyTime (fun g => i g + 1) encIn encUnary)
  have h3 : ComputableInPolyTime (fun g => ((d g : ℕ) : ℚ)) encIn encRat := natCast_unary_poly hd
  have h4 := ComputableInPolyTime.rat_le' h1 h3
  have h5 := ComputableInPolyTime.rat_lt' h3 h2
  fun_prop
abbrev TIn := Ctx × (ℕ × ℕ × ℕ)
abbrev encTIn : TIn ↪ List Bool := encPair encCtx (encPair encUnary (encPair encUnary encUnary))
theorem tripleSetsL_poly (m : ℕ) : ComputableInPolyTime
    (fun q : TIn => tripleSetsL q.1 m q.2.1 q.2.2.1 q.2.2.2) encTIn (encPair encBits encBits) := by
  unfold tripleSetsL
  have hc : ComputableInPolyTime (fun q : TIn => q.1) encTIn encCtx := by fun_prop
  have hp1 : ComputableInPolyTime (fun r : TIn × ℕ =>
      inBinL m r.1.2.2.2 (degL r.1.1 (univL r.1.1) r.2)) (encPair encTIn encUnary) encBool :=
    inBinL_poly m (by fun_prop) (by fun_prop)
  have hS : ComputableInPolyTime (fun q : TIn => filterL q.1 (nbL q.1 q.2.1)
      fun w => inBinL m q.2.2.2 (degL q.1 (univL q.1) w)) encTIn encBits :=
    filterLWI hc (by fun_prop) hp1
  have hp2 : ComputableInPolyTime (fun r : TIn × ℕ =>
      inBinL m r.1.2.2.1 (degL r.1.1 (filterL r.1.1 (nbL r.1.1 r.1.2.1)
        fun w => inBinL m r.1.2.2.2 (degL r.1.1 (univL r.1.1) w)) r.2))
      (encPair encTIn encUnary) encBool := by
    have hS' : ComputableInPolyTime (fun r : TIn × ℕ => filterL r.1.1 (nbL r.1.1 r.1.2.1)
        fun w => inBinL m r.1.2.2.2 (degL r.1.1 (univL r.1.1) w)) (encPair encTIn encUnary) encBits :=
      hS.comp (by fun_prop)
    exact inBinL_poly m (by fun_prop) (by fun_prop)
  have hT : ComputableInPolyTime (fun q : TIn => filterL q.1 (univL q.1)
      fun w => inBinL m q.2.2.1 (degL q.1 (filterL q.1 (nbL q.1 q.2.1)
        fun w => inBinL m q.2.2.2 (degL q.1 (univL q.1) w)) w)) encTIn encBits :=
    filterLWI hc (by fun_prop) hp2
  fun_prop
theorem tripleRunL_poly (l m R : ℕ) : ComputableInPolyTime
    (fun q : TIn => tripleRunL q.1 l m R q.2.1 q.2.2.1 q.2.2.2) encTIn (encOption encOut) := by
  unfold tripleRunL
  have hc : ComputableInPolyTime (fun q : TIn => q.1) encTIn encCtx := by fun_prop
  have hST := tripleSetsL_poly m
  have hfst : ComputableInPolyTime (fun s : List Bool × List Bool => s.1) (encPair encBits encBits)
      encBits := by fun_prop
  have hsnd : ComputableInPolyTime (fun s : List Bool × List Bool => s.2) (encPair encBits encBits)
      encBits := by fun_prop
  have hS0 := hfst.comp hST
  have hT0 := hsnd.comp hST
  have hS : ComputableInPolyTime (fun q : TIn => (tripleSetsL q.1 m q.2.1 q.2.2.1 q.2.2.2).1)
      encTIn encBits := hS0
  have hT : ComputableInPolyTime (fun q : TIn => (tripleSetsL q.1 m q.2.1 q.2.2.1 q.2.2.2).2)
      encTIn encBits := hT0
  have hgA : ComputableInPolyTime (fun q : TIn => (q.1, (tripleSetsL q.1 m q.2.1 q.2.2.1 q.2.2.2).2))
      encTIn (encPair encCtx encBits) := by fun_prop
  have hA0 := (approxISL_poly l).comp hgA
  have hA : ComputableInPolyTime (fun q : TIn => approxISL q.1 l (tripleSetsL q.1 m q.2.1 q.2.2.1 q.2.2.2).2)
      encTIn encBits := hA0
  have hreg := regularizeL_poly' hc hS hT
  have hR : ComputableInPolyTime (fun q : TIn => roundsL q.1 q.2.1 R
      (regularizeL q.1 (tripleSetsL q.1 m q.2.1 q.2.2.1 q.2.2.2).1 (tripleSetsL q.1 m q.2.1 q.2.2.1 q.2.2.2).2).1.1
      (regularizeL q.1 (tripleSetsL q.1 m q.2.1 q.2.2.1 q.2.2.2).1 (tripleSetsL q.1 m q.2.1 q.2.2.1 q.2.2.2).2).1.2
      (regularizeL q.1 (tripleSetsL q.1 m q.2.1 q.2.2.1 q.2.2.2).1 (tripleSetsL q.1 m q.2.1 q.2.2.1 q.2.2.2).2).2)
      encTIn (encOption encOut) :=
    by
      have p11 : ComputableInPolyTime (fun s : (List Bool × List Bool) × ℚ => s.1.1)
          (encPair (encPair encBits encBits) encRat) encBits := by fun_prop
      have p12 : ComputableInPolyTime (fun s : (List Bool × List Bool) × ℚ => s.1.2)
          (encPair (encPair encBits encBits) encRat) encBits := by fun_prop
      have p2 : ComputableInPolyTime (fun s : (List Bool × List Bool) × ℚ => s.2)
          (encPair (encPair encBits encBits) encRat) encRat := by fun_prop
      have h11 := p11.comp hreg
      have h12 := p12.comp hreg
      have h2 := p2.comp hreg
      have hv : ComputableInPolyTime (fun q : TIn => q.2.1) encTIn encUnary := by fun_prop
      have h := roundsL_poly' R hc hv h11 h12 h2
      exact h
  have hE : ComputableInPolyTime (fun q : TIn => encSetL q.1
      (approxISL q.1 l (tripleSetsL q.1 m q.2.1 q.2.2.1 q.2.2.2).2)) encTIn encOut := by fun_prop
  have hcons : ComputableInPolyTime (fun q : TIn => some ((1 : ℤ) :: encSetL q.1
      (approxISL q.1 l (tripleSetsL q.1 m q.2.1 q.2.2.1 q.2.2.2).2))) encTIn (encOption encOut) := by
    fun_prop
  have hcond : ComputableInPolyTime (fun q : TIn =>
      (independentL q.1 (approxISL q.1 l (tripleSetsL q.1 m q.2.1 q.2.2.1 q.2.2.2).2) &&
        decide (q.1.1.1 ≤ q.1.2.1 * cardL q.1 (approxISL q.1 l (tripleSetsL q.1 m q.2.1 q.2.2.1 q.2.2.2).2))))
      encTIn encBool := by fun_prop
  exact ComputableInPolyTime.ite' hcond hcons hR
theorem tripleListL_poly (m : ℕ) : ComputableInPolyTime (fun c : Ctx => tripleListL c m) encCtx
    (encList (encPair encUnary (encPair encUnary encUnary))) := by
  unfold tripleListL
  have hj : ComputableInPolyTime (fun r : ((Ctx × ℕ) × ℕ) × ℕ => (r.1.1.2, r.1.2, r.2))
      (encPair (encPair (encPair encCtx encUnary) encUnary) encUnary)
      (encPair encUnary (encPair encUnary encUnary)) := by fun_prop
  have hi : ComputableInPolyTime (fun r : (Ctx × ℕ) × ℕ =>
      (List.range (m * (r.1.1.1.1 + 1) + 1)).map fun j => (r.1.2, r.2, j))
      (encPair (encPair encCtx encUnary) encUnary) (encList (encPair encUnary (encPair encUnary encUnary))) :=
    ComputableInPolyTime.mapWithInput (by fun_prop) hj
  have hv : ComputableInPolyTime (fun r : Ctx × ℕ =>
      (List.range (m * (r.1.1.1 + 1) + 1)).flatMap fun i =>
        (List.range (m * (r.1.1.1 + 1) + 1)).map fun j => (r.2, i, j))
      (encPair encCtx encUnary) (encList (encPair encUnary (encPair encUnary encUnary))) :=
    ComputableInPolyTime.flatMapWithInput (by fun_prop) hi
  exact ComputableInPolyTime.flatMapWithInput (by fun_prop) hv
theorem algCtxL_eq (c : Ctx) (l m R : ℕ) : algCtxL c l m R =
    (commonPhaseL c).elim
      (((tripleListL c m).findSome? (fun x => tripleRunL c l m R x.1 x.2.1 x.2.2)).elim [0] id) id := by
  unfold algCtxL
  cases commonPhaseL c with
  | some out => rfl
  | none =>
    cases (tripleListL c m).findSome? (fun x => tripleRunL c l m R x.1 x.2.1 x.2.2) <;> rfl
theorem algCtxL_poly (l m R : ℕ) : ComputableInPolyTime (fun c : Ctx => algCtxL c l m R) encCtx
    encOut := by
  simp only [algCtxL_eq]
  have hcp : ComputableInPolyTime commonPhaseL encCtx (encOption encOut) := commonPhaseL_poly
  have hrun : ComputableInPolyTime (fun p : Ctx × (ℕ × ℕ × ℕ) => tripleRunL p.1 l m R p.2.1 p.2.2.1 p.2.2.2)
      (encPair encCtx (encPair encUnary (encPair encUnary encUnary))) (encOption encOut) :=
    tripleRunL_poly l m R
  have hfs : ComputableInPolyTime (fun c : Ctx =>
      (tripleListL c m).findSome? (fun x => tripleRunL c l m R x.1 x.2.1 x.2.2)) encCtx
      (encOption encOut) := findSomeWI (tripleListL_poly m) hrun
  have hin : ComputableInPolyTime (fun c : Ctx =>
      ((tripleListL c m).findSome? (fun x => tripleRunL c l m R x.1 x.2.1 x.2.2)).elim [0] id) encCtx
      encOut :=
    ComputableInPolyTime.optionElimWithInput (body := fun (_ : Ctx) (o : List ℤ) => id o) hfs
      (ComputableInPolyTime.const _) (by fun_prop)
  exact ComputableInPolyTime.optionElimWithInput (body := fun (_ : Ctx) (o : List ℤ) => id o) hcp hin
    (by fun_prop)
end DNR9
open DNR9 in
theorem algL_poly (p : PrmT) : ComputableInPolyTime (fun x : ℕ × List Bool => algL p x.1 x.2)
    (encPair encUnary encBits) encOut := by
  unfold algL
  have h := (algCtxL_poly p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).comp (mkCtx_poly p)
  exact h
end RecGaussColoring.Main.DNR


end DNAp24

section DNAp25
set_option autoImplicit false
open Turing.MultiTapeTM
namespace RecGaussColoring.Main.DNR
open RecGaussColoring.Main RecGaussColoring.Main.DN
namespace DNR10
theorem getD_flatMap_block {α β : Type} (n : ℕ) (g : α → List β) (hlen : ∀ a, (g a).length = n) (d : β) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length) (v : ℕ), v < n →
      (l.flatMap g).getD (i * n + v) d = (g (l[i]'hi)).getD v d := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi v hv
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hv)]
    | succ i =>
      have hi' : i < l.length := by simp at hi; omega
      have : (i + 1) * n + v = (g a).length + (i * n + v) := by rw [hlen]; ring
      rw [this, List.getD_append_right _ _ _ _ (by omega)]
      simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ]
      exact ih i hi' v hv
theorem tail_encGraph (I : Graph3) : (encGraph I).tail = (by
    classical
    exact (List.finRange I.n).flatMap fun i =>
      (List.finRange I.n).map fun j => if I.G.Adj i j then (1 : ℤ) else 0) := by
  unfold encGraph; rfl
theorem length_tail_encGraph (I : Graph3) : (encGraph I).tail.length = I.n * I.n := by
  classical
  rw [tail_encGraph]
  simp [List.length_flatMap, List.sum_replicate]
theorem parseN_eq (k : ℕ) (t : List ℤ) : parseN (k : ℤ) t = min t.length k := by
  unfold parseN
  generalize t.length = m
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ] at *
    simp [List.filter_append] at *
    rw [ih]
    by_cases h : m < k
    · have h' : ((m : ℤ) < (k : ℤ)) := by exact_mod_cast h
      simp [h']; omega
    · have h' : ¬ ((m : ℤ) < (k : ℤ)) := by exact_mod_cast h
      simp [h']; omega
end DNR10
open DNR10 in
theorem adjRep_encGraph (I : Graph3) : AdjRep I ((encGraph I).tail.map fun z => decide (z = 1)) := by
  classical
  intro u v
  have h0 : (false : Bool) = (fun z : ℤ => decide (z = 1)) 0 := by decide
  rw [h0, List.getD_map]
  rw [tail_encGraph]
  rw [getD_flatMap_block I.n _ (by intro a; simp) 0 (List.finRange I.n) u.val (by simp) v.val v.isLt]
  simp only [List.getElem_finRange]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_finRange]
  split_ifs with h
  · simp only [Fin.cast_mk, Fin.eta] at h; simp [h]
  · simp only [Fin.cast_mk, Fin.eta] at h; simp [h]
open DNR10 in
theorem F_correct (P : Prm) (I : Graph3) : F (prmT P) (encGraph I) = alg P I := by
  have hE : encGraph I = (I.n : ℤ) :: (encGraph I).tail := by unfold encGraph; rfl
  have hlen := length_tail_encGraph I
  have hN : parseN (I.n : ℤ) (encGraph I).tail = I.n := by
    rw [parseN_eq, hlen]
    exact Nat.min_eq_right (by
      rcases Nat.eq_zero_or_pos I.n with h | h
      · rw [h]
      · exact Nat.le_mul_of_pos_left _ h)
  rw [hE]
  simp only [F]
  rw [if_pos ⟨by rw [hN], by rw [hN, hlen]⟩, hN]
  exact alg_mirror I _ P (adjRep_encGraph I)
open DNR10 in
theorem encGraph_bitSize (I : Graph3) : CongruencyTU.bitSize (encGraph I) ≤ 3 * (graphSize I + 1) ^ 3 := by
  classical
  have hE : encGraph I = (I.n : ℤ) :: (encGraph I).tail := by unfold encGraph; rfl
  have hlen := length_tail_encGraph I
  have hmem : ∀ z ∈ (encGraph I).tail, z = 0 ∨ z = 1 := by
    intro z hz
    rw [tail_encGraph] at hz
    simp only [List.mem_flatMap, List.mem_map] at hz
    obtain ⟨i, -, j, -, rfl⟩ := hz
    split_ifs <;> simp
  have htail : ((encGraph I).tail.map fun z => 1 + Nat.size z.natAbs).sum ≤ (encGraph I).tail.length * 2 := by
    have := List.sum_le_card_nsmul ((encGraph I).tail.map fun z => 1 + Nat.size z.natAbs) 2 (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      rcases hmem z hz with rfl | rfl <;> decide)
    simpa using this
  have hsz : Nat.size I.n ≤ I.n := Nat.size_le.mpr (Nat.lt_two_pow_self)
  unfold CongruencyTU.bitSize
  rw [hE, List.map_cons, List.sum_cons]
  rw [hlen] at htail
  simp only [Int.natAbs_natCast, graphSize]
  have h1 : 1 + Nat.size I.n + I.n * I.n * 2 ≤ 3 * (I.n + 1) ^ 3 := by nlinarith
  omega
namespace DNR10
theorem parseN_countP (h : ℤ) (t : List ℤ) :
    parseN h t = (List.range t.length).countP (fun i : ℕ => decide ((i : ℤ) < h)) := by
  unfold parseN
  generalize t.length = m
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ] at *
    simp [List.filter_append, List.countP_append] at *
    rw [ih]
    by_cases hm : (m : ℤ) < h <;> simp [hm]
def Nf (l : List ℤ) : ℕ := (List.range l.tail.length).countP (fun i : ℕ => decide ((i : ℤ) < l.headD 0))
def bitsF (l : List ℤ) : List Bool := l.tail.map fun z => if decide (z ≤ 1) then decide (1 ≤ z) else false
theorem F_eq (p : PrmT) : F p = fun l =>
    if l.isEmpty then [0] else
    if decide ((Nf l : ℤ) ≤ l.headD 0) then
    if decide (l.headD 0 ≤ (Nf l : ℤ)) then
    if decide (((Nf l : ℤ) * (Nf l : ℤ)) ≤ (l.tail.length : ℤ)) then
    if decide ((l.tail.length : ℤ) ≤ (Nf l : ℤ) * (Nf l : ℤ)) then
      algL p (Nf l) (bitsF l) else [0] else [0] else [0] else [0] := by
  funext l
  cases l with
  | nil => simp [F]
  | cons h t =>
    have hN : Nf (h :: t) = parseN h t := by rw [parseN_countP]; rfl
    have hB : bitsF (h :: t) = t.map fun z => decide (z = 1) := by
      unfold bitsF
      apply List.map_congr_left; intro z _
      by_cases h1 : z ≤ 1 <;> by_cases h2 : 1 ≤ z <;> simp [h1, h2] <;> omega
    simp only [F, hN, hB, List.isEmpty_cons, List.headD_cons, List.tail_cons, Bool.false_eq_true, if_false]
    generalize parseN h t = N
    generalize hL : t.length = L
    by_cases d1 : (N:ℤ) ≤ h <;> by_cases d2 : h ≤ (N:ℤ) <;>
      by_cases d3 : (N:ℤ) * N ≤ (L:ℤ) <;> by_cases d4 : (L:ℤ) ≤ (N:ℤ) * N <;>
      simp only [d1, d2, d3, d4, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;>
      (split_ifs with hc <;>
        first
        | rfl
        | (exfalso; obtain ⟨e1, e2⟩ := hc
           have e2' : ((N:ℤ) * N) = (L:ℤ) := by exact_mod_cast e2
           omega)
        | (exfalso; apply hc
           have e3 : ((N:ℤ) * N) = (L:ℤ) := by linarith
           exact ⟨by omega, by exact_mod_cast e3⟩))
section
open Turing.MultiTapeTM.ComputableInPolyTime
theorem hhead : ComputableInPolyTime (fun l : List ℤ => l.headD 0) encOut encIntBin := headD 0
theorem htail : ComputableInPolyTime (fun l : List ℤ => l.tail) encOut encOut :=
  .of_tidy (ComputableTidilyInPolyTime.tail (encA := encIntBin))
theorem hlen : ComputableInPolyTime (fun l : List ℤ => l.tail.length) encOut encUnary :=
  (length_list encIntBin).comp htail
theorem hcast : ComputableInPolyTime (fun n : ℕ => (n : ℤ)) encUnary encIntBin :=
  intBin_natCast.comp unary_to_binary
theorem hle : ComputableInPolyTime (fun q : ℤ × ℤ => decide (q.1 ≤ q.2)) (encPair encIntBin encIntBin) encBool :=
  .of_tidy ComputableTidilyInPolyTime.intBin_le
theorem hN : ComputableInPolyTime Nf encOut encUnary := by
  have hrange : ComputableInPolyTime (fun l : List ℤ => List.range l.tail.length) encOut (encList encUnary) :=
    (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.range).comp hlen
  have hlt : ComputableInPolyTime (fun q : ℤ × ℤ => decide (q.1 < q.2)) (encPair encIntBin encIntBin) encBool :=
    .of_tidy ComputableTidilyInPolyTime.intBin_lt
  have htest : ComputableInPolyTime (fun q : List ℤ × ℕ => decide ((q.2 : ℤ) < q.1.headD 0))
      (encPair encOut encUnary) encBool :=
    hlt.comp ((hcast.comp (snd encOut encUnary)).prod (hhead.comp (fst encOut encUnary)))
  exact countPWithInput hrange htest
theorem hNz : ComputableInPolyTime (fun l => (Nf l : ℤ)) encOut encIntBin := hcast.comp hN
theorem hNN : ComputableInPolyTime (fun l => (Nf l : ℤ) * (Nf l : ℤ)) encOut encIntBin :=
  (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.intBin_mul).comp (hNz.prod hNz)
theorem hLz : ComputableInPolyTime (fun l : List ℤ => (l.tail.length : ℤ)) encOut encIntBin := hcast.comp hlen
theorem hc1 : ComputableInPolyTime (fun l => decide ((Nf l : ℤ) ≤ l.headD 0)) encOut encBool :=
  hle.comp (hNz.prod hhead)
theorem hc2 : ComputableInPolyTime (fun l : List ℤ => decide (l.headD 0 ≤ (Nf l : ℤ))) encOut encBool :=
  hle.comp (hhead.prod hNz)
theorem hc3 : ComputableInPolyTime (fun l => decide ((Nf l : ℤ) * (Nf l : ℤ) ≤ (l.tail.length : ℤ)))
    encOut encBool := hle.comp (hNN.prod hLz)
theorem hc4 : ComputableInPolyTime (fun l => decide ((l.tail.length : ℤ) ≤ (Nf l : ℤ) * (Nf l : ℤ)))
    encOut encBool := hle.comp (hLz.prod hNN)
theorem hone : ComputableInPolyTime (fun z : ℤ => if decide (z ≤ 1) then decide (1 ≤ z) else false)
    encIntBin encBool := by
  have hid : ComputableInPolyTime (fun z : ℤ => z) encIntBin encIntBin := id'
  have k1 : ComputableInPolyTime (fun _ : ℤ => (1 : ℤ)) encIntBin encIntBin := const _
  exact ite' (hle.comp (hid.prod k1)) (hle.comp (k1.prod hid)) (const _)
theorem hbits : ComputableInPolyTime bitsF encOut encBits := by
  have hmap : ComputableInPolyTime (fun l : List ℤ =>
      l.tail.map fun z => if decide (z ≤ 1) then decide (1 ≤ z) else false) encOut (encList encBool) :=
    .of_tidy (ComputableTidilyInPolyTime.mapWithInput htail.tidy (hone.comp (snd encOut encIntBin)).tidy)
  exact listToBits.comp hmap
theorem halg (p : PrmT) : ComputableInPolyTime (fun l => algL p (Nf l) (bitsF l)) encOut encOut := by
  have h := (algL_poly p).comp (hN.prod hbits)
  exact h
theorem hempty : ComputableInPolyTime (fun l : List ℤ => l.isEmpty) encOut encBool :=
  .of_tidy (ComputableTidilyInPolyTime.listIsEmpty (encA := encIntBin))
theorem F_poly_aux (p : PrmT) : ComputableInPolyTime (F p) encOut encOut := by
  rw [F_eq]
  have k0 : ComputableInPolyTime (fun _ : List ℤ => ([0] : List ℤ)) encOut encOut := const _
  exact ite' hempty k0 (ite' hc1 (ite' hc2 (ite' hc3 (ite' hc4 (halg p) k0) k0) k0) k0)
end
end DNR10
theorem F_poly (p : PrmT) : ComputableInPolyTime (F p) encOut encOut := DNR10.F_poly_aux p
end RecGaussColoring.Main.DNR


end DNAp25

open RecGaussColoring.Main RecGaussColoring.Main.DN RecGaussColoring.Main.DNR in
theorem solution (P : Prm) :
    CongruencyTU.DetSolves encGraph graphSize (fun _ => True) (fun I out => out = alg P I) := by
  have h := TM2RAM.det_bridge encGraph graphSize (fun _ => True) (F (prmT P)) (F_poly (prmT P)) 3 3
    encGraph_bitSize
  obtain ⟨Pr, p, q, hPr⟩ := h
  refine ⟨Pr, p, q, fun I hI => ?_⟩
  obtain ⟨h1, h2⟩ := hPr I hI
  exact ⟨h1, by rw [h2, F_correct]⟩
