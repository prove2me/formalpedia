-- Prove2me | solution 1 for DynApproxIdx.Main.static_errata_root_direct
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T10:57:49.989503+00:00
-- url     : https://prove2.me/submissions/a8ac78dd-a31d-44a3-9aff-7ceb97fed449

import Definitions.hex_ec.hex_8d.Def_DynApproxIdx_Main_StaticRootOutput
import Theorems.hex_ff.hex_62.Thm_DynApproxIdx_Main_static_errata_native_primary
set_option autoImplicit false
namespace DynApproxIdx.Main.MachineLemmas
variable {w : ℕ}
theorem root_toNat_add_of_lt (x y : BitVec w) (h : x.toNat + y.toNat < 2 ^ w) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

theorem root_toNat_sub_of_le (x y : BitVec w) (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]
  have hx := x.isLt
  have hy := y.isLt
  generalize 2 ^ w = M at *
  have e : M - y.toNat + x.toNat = (x.toNat - y.toNat) + M := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
theorem root_msb_false_of_lt (x : BitVec w) (h : x.toNat < 2 ^ (w-1)) : x.msb = false := by
  rw [BitVec.msb_eq_decide]
  simp only [decide_eq_false_iff_not, Nat.not_le]
  exact h
end DynApproxIdx.Main.MachineLemmas
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynBrooks (Config Instr)
variable {w : ℕ}
theorem root_run_succ_apply (P : OracleProgram) (corpus : Corpus) (x : Config w) (t : ℕ) :
    run P corpus x (t+1) = run P corpus (step P corpus x) t := by
  simp only [run]; exact Function.iterate_succ_apply _ _ _
theorem root_step_word (P : OracleProgram) (corpus : Corpus) (x : Config w) (i : Instr)
    (h : P[x.pc]? = some (.word i)) :
    step P corpus x = DynBrooks.step (P.map underlying) (fun _ => 0) x := by
  simp [step, h]
theorem root_assign_mem_self (x : Config w) (a : ℕ) (v : BitVec w) : (x.assign a v).mem a = v := by
  simp [DynBrooks.Config.assign]

theorem root_assign_mem_ne (x : Config w) (a b : ℕ) (v : BitVec w) (h : b ≠ a) :
    (x.assign a v).mem b = x.mem b := by
  simp [DynBrooks.Config.assign, Function.update, h]
theorem root_s4b_step_sub (P : OracleProgram) (corpus : Corpus) (x : Config w) (i j k : ℕ)
    (h : P[x.pc]? = some (.word (.sub i j k))) :
    step P corpus x = x.assign i (x.mem j - x.mem k) := by
  rw [root_step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem root_s4b_step_add (P : OracleProgram) (corpus : Corpus) (x : Config w) (i j k : ℕ)
    (h : P[x.pc]? = some (.word (.add i j k))) :
    step P corpus x = x.assign i (x.mem j + x.mem k) := by
  rw [root_step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem root_s4b_step_load (P : OracleProgram) (corpus : Corpus) (x : Config w) (i j : ℕ)
    (h : P[x.pc]? = some (.word (.load i j))) :
    step P corpus x = x.assign i (x.mem (x.mem j).toNat) := by
  rw [root_step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem root_s4b_step_jmp (P : OracleProgram) (corpus : Corpus) (x : Config w) (l : ℕ)
    (h : P[x.pc]? = some (.word (.jmp l))) :
    step P corpus x = { x with pc := l } := by
  rw [root_step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem root_s4b_step_bltz_taken (P : OracleProgram) (corpus : Corpus) (x : Config w) (i l : ℕ)
    (h : P[x.pc]? = some (.word (.bltz i l))) (hm : (x.mem i).msb = true) :
    step P corpus x = { x with pc := l } := by
  rw [root_step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying, hm]

theorem root_s4b_step_bltz_fall (P : OracleProgram) (corpus : Corpus) (x : Config w) (i l : ℕ)
    (h : P[x.pc]? = some (.word (.bltz i l))) (hm : (x.mem i).msb = false) :
    step P corpus x = { x with pc := x.pc + 1 } := by
  rw [root_step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying, hm]
theorem root_s4b_not_completed_at (P : OracleProgram) (z : Config w) (i : Instr)
    (hz : P[z.pc]? = some (.word i)) (hi : ∀ r, i ≠ .read r) : ¬ Completed P z := by
  rintro ⟨_, r, hr⟩
  rw [hz] at hr
  simp only [Option.some.injEq, Instruction.word.injEq] at hr
  exact hi r hr
theorem root_s4b_pow_half {w : ℕ} (hw : 1 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring

theorem root_s4b_msb_sub_lt (a b : BitVec w) (hw : 1 ≤ w) (hab : a.toNat < b.toNat)
    (hb : b.toNat < 2 ^ (w - 1)) : (a - b).msb = true := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have h2 : 2 ^ (v + 1) = 2 * 2 ^ v := by ring
  have ha := a.isLt
  simp only [Nat.add_sub_cancel] at hb
  have e : (a - b).toNat = 2 ^ (v + 1) - b.toNat + a.toNat := by
    rw [BitVec.toNat_sub]
    apply Nat.mod_eq_of_lt
    omega
  rw [BitVec.msb_eq_decide, e]
  simp only [Nat.add_sub_cancel, decide_eq_true_eq]
  omega

theorem root_s4b_msb_sub_ge (a b : BitVec w) (hba : b.toNat ≤ a.toNat)
    (ha : a.toNat < 2 ^ (w - 1)) : (a - b).msb = false := by
  apply MachineLemmas.root_msb_false_of_lt
  rw [MachineLemmas.root_toNat_sub_of_le a b hba]
  omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}

theorem Stable.root_refl (x : Config w) : Stable x x := ⟨rfl,rfl,fun _ _ => rfl⟩
theorem Stable.root_upd (x : Config w) (d : ℕ) (v : BitVec w) (h : ¬protectedCell d) :
    Stable x (x.assign d v) :=
  ⟨rfl,rfl,fun j hj => root_assign_mem_ne x d j v (by intro e;subst j;contradiction)⟩
variable {P : OracleProgram} {corpus : Corpus} {x y : Config w} {budget : ℕ} {post : Config w → Prop}
theorem root_subMove (corpus : Corpus) {d i j : ℕ}
    (h : P[x.pc]? = some (.word (.sub d i j))) (hd : ¬protectedCell d) :
    Moves P corpus x (x.assign d (x.mem i - x.mem j)) :=
  ⟨root_s4b_step_sub P corpus x d i j h,root_s4b_not_completed_at P x _ h (by simp), Stable.root_upd _ _ _ hd⟩

theorem root_jumpMove (corpus : Corpus) {l : ℕ} (h : P[x.pc]? = some (.word (.jmp l))) :
    Moves P corpus x {x with pc := l} :=
  ⟨root_s4b_step_jmp P corpus x l h,root_s4b_not_completed_at P x _ h (by simp),Stable.root_refl _⟩

theorem root_takeMove (corpus : Corpus) {i l : ℕ} (h : P[x.pc]? = some (.word (.bltz i l)))
    (hm : (x.mem i).msb = true) :
    Moves P corpus x {x with pc := l} :=
  ⟨root_s4b_step_bltz_taken P corpus x _ _ h hm,root_s4b_not_completed_at P x _ h (by simp),Stable.root_refl _⟩

theorem root_fallMove (corpus : Corpus) {i l : ℕ} (h : P[x.pc]? = some (.word (.bltz i l)))
    (hm : (x.mem i).msb = false) :
    Moves P corpus x {x with pc := x.pc + 1} :=
  ⟨root_s4b_step_bltz_fall P corpus x _ _ h hm,root_s4b_not_completed_at P x _ h (by simp),Stable.root_refl _⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.MachineLemmas
variable {w : ℕ}
theorem root_toNat_one (hw : 1 < 2 ^ w) : (1 : BitVec w).toNat = 1 := by
  show (BitVec.ofNat w 1).toNat = 1
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
end DynApproxIdx.Main.MachineLemmas
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynBrooks (Config Instr)
open ErrataDivergence (Word lcp)
variable {w : ℕ}
theorem root_run_add (P : OracleProgram) (corpus : Corpus) (x : Config w) (m n : ℕ) :
    run P corpus x (m + n) = run P corpus (run P corpus x n) m := by
  simp only [run]; exact Function.iterate_add_apply _ _ _ _
theorem Silent.root_add {P : OracleProgram} {corpus : Corpus} {x : Config w} {m n : ℕ}
    (hm : Silent P corpus x m) (hn : Silent P corpus (run P corpus x m) n) :
    Silent P corpus x (m + n) := by
  intro j hj
  by_cases hjm : j < m
  · exact hm j hjm
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + m := ⟨j - m, by omega⟩
    rw [root_run_add]
    exact hn j' (by omega)
theorem root_step_length (P : OracleProgram) (corpus : Corpus) (x : Config w) (d hd : ℕ)
    (h : P[x.pc]? = some (.length d hd)) :
    step P corpus x = x.assign d (BitVec.ofNat w (wordAt corpus (x.mem hd).toNat).length) := by
  simp [step, h]
theorem root_step_lce (P : OracleProgram) (corpus : Corpus) (x : Config w) (d h1 i1 h2 i2 : ℕ)
    (h : P[x.pc]? = some (.lce d h1 i1 h2 i2)) :
    step P corpus x = x.assign d
      (BitVec.ofNat w (lcp ((wordAt corpus (x.mem h1).toNat).drop (x.mem i1).toNat)
        ((wordAt corpus (x.mem h2).toNat).drop (x.mem i2).toNat))) := by
  simp [step, h]
theorem root_lcp_le_right (s t : Word) : lcp s t ≤ t.length := by
  induction s generalizing t with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases t with
    | nil => simp [lcp]
    | cons y ys =>
      have := ih ys
      rw [lcp, List.length_cons]
      split <;> omega
theorem root_lcp_take : ∀ (s t : Word) (n : ℕ), lcp (s.take n) t = min n (lcp s t)
  | [], t, n => by simp [lcp]
  | x :: xs, [], n => by cases n <;> simp [lcp]
  | x :: xs, y :: ys, 0 => by simp [lcp]
  | x :: xs, y :: ys, n + 1 => by
    by_cases h : x = y
    · simp [lcp, h, root_lcp_take xs ys n] <;> omega
    · simp [lcp, h]
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
namespace DynApproxIdx.Main.MajorityReference
open DynApproxIdx.Main.ErrataDivergence (Word lcp)

theorem root_choose_spec {keys : List Word} {c : ℕ} (h : choose keys = some c) :
    keys.length < 2 * (child c keys).length := by
  have := List.find?_some h
  simpa using this

theorem root_mem_child {c : ℕ} {keys : List Word} {v : Word} (h : v ∈ child c keys) :
    (c :: v) ∈ keys := by
  unfold child at h
  rw [List.mem_filterMap] at h
  obtain ⟨w, hw, hv⟩ := h
  cases w with
  | nil => simp at hv
  | cons x xs =>
    by_cases hc : c = x
    · simp [hc] at hv
      subst hv
      subst hc
      exact hw
    · simp [hc] at hv

theorem root_path_prefix (f : ℕ) : ∀ (keys : List Word), keys ≠ [] →
    ∃ v ∈ keys, path f keys <+: v := by
  induction f with
  | zero =>
    intro keys hk
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil keys hk
    exact ⟨v, hv, by simp [path]⟩
  | succ f ih =>
    intro keys hk
    cases hc : choose keys with
    | none =>
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil keys hk
      exact ⟨v, hv, by simp [path, hc]⟩
    | some c =>
      have hlen := root_choose_spec hc
      have hne : child c keys ≠ [] := by
        intro h0; rw [h0] at hlen; simp at hlen
      obtain ⟨v, hv, hpre⟩ := ih (child c keys) hne
      refine ⟨c :: v, root_mem_child hv, ?_⟩
      simpa [path, hc] using hpre

theorem root_heavy_prefix {keys : List Word} (hk : keys ≠ []) :
    ∃ v ∈ keys, heavy keys <+: v := root_path_prefix _ keys hk
end DynApproxIdx.Main.MajorityReference
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}

variable {P : OracleProgram} {corpus : Corpus} {K T : ℕ → Prop} {x y z : Config w}
variable {n l : ℕ} {a c : List ℕ}

theorem Sends.root_last (h : Sends P corpus K x y n a) :
    y.input = x.input ∧ ∀ i, K i → y.mem i = x.mem i := by
  obtain ⟨t,_,rfl,_,hh,_⟩ := h
  exact hh _ le_rfl

theorem Sends.root_chain (h : Sends P corpus K x y n a) (g : Sends P corpus K y z l c) :
    Sends P corpus K x z (n+l) (a++c) := by
  have h0 := h.root_last
  obtain ⟨u,hu,rfl,hs,hf,ho⟩ := h
  obtain ⟨v,hv,rfl,gs,gf,go⟩ := g
  refine ⟨u+v,Nat.add_le_add hu hv,?_,hs.root_add gs,?_,?_⟩
  · rw [Nat.add_comm,root_run_add]
  · intro j hj
    by_cases hj' : j ≤ u
    · exact hf j hj'
    obtain ⟨i,rfl⟩ : ∃ i, j = i+u := ⟨j-u,by omega⟩
    rw [root_run_add]
    have hi := gf i (by omega)
    exact ⟨hi.1.trans h0.1,fun k hk => (hi.2 k hk).trans (h0.2 k hk)⟩
  · rw [go,ho,List.append_assoc]

theorem Sends.root_weaken (h : Sends P corpus K x y n a) (ht : ∀ i, T i → K i) (hn : n ≤ l) :
    Sends P corpus T x y l a := by
  obtain ⟨u,hu,hr,hs,hf,ho⟩ := h
  exact ⟨u,hu.trans hn,hr,hs,fun j hj =>
    ⟨(hf j hj).1,fun i hi => (hf j hj).2 i (ht i hi)⟩,ho⟩

theorem Moves.root_sends (h : Moves P corpus x y) (hk : ∀ i, K i → y.mem i = x.mem i) :
    Sends P corpus K x y 1 [] := by
  refine ⟨1,le_rfl,h.1,fun j hj => ?_,?_,by rw [h.2.2.2.1,List.append_nil]⟩
  · have : j = 0 := by omega
    subst j;exact h.2.1
  · intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact ⟨rfl,fun _ _ => rfl⟩
    · rw [show run P corpus x 1 = y from h.1]
      exact ⟨h.2.2.1,hk⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ} {x : Config w} {P : OracleProgram} {lo hi : ℕ}
theorem root_sub_pair (corpus : Corpus) (h : P[x.pc]? = some (.word (.sub 4 lo hi))) :
    ∃ y, Sends P corpus keepPair x y 1 [] ∧ y.pc = x.pc+1 ∧ y.mem 4 = x.mem lo - x.mem hi := by
  have hm := root_subMove (x := x) corpus h (by simp [protectedCell])
  exact ⟨_,hm.root_sends (fun i hi => root_assign_mem_ne x 4 i _ hi),rfl,root_assign_mem_self _ _ _⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open ErrataDivergence

variable {P : OracleProgram} {x : Config w} {b : ℕ} {d i j : ℕ}

theorem put (corpus : Corpus) (d : ℕ) (v : BitVec w) (h : step P corpus x = x.assign d v)
    (hn : ¬ Completed P x) (n : ℕ) (hv : v.toNat = n) :
    ∃ y, Sends P corpus (avoids d) x y 1 [] ∧ y.pc = x.pc + 1 ∧ (y.mem d).toNat = n := by
  refine ⟨x.assign d v,⟨1,le_rfl,h,?_,?_,by simp [DynBrooks.Config.assign]⟩,rfl,?_⟩
  · intro j hj
    have : j = 0 := by omega
    subst j;exact hn
  · intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact ⟨rfl,fun _ _ => rfl⟩
    · rw [show run P corpus x 1 = _ from h]
      exact ⟨rfl,fun i hi => root_assign_mem_ne x d i _ hi⟩
  · rw [root_assign_mem_self,hv]

theorem put_one (corpus : Corpus) (hw : 1 < 2^w) (h : P[x.pc]? = some (.word (.one d))) :
    ∃ y, Sends P corpus (avoids d) x y 1 [] ∧ y.pc = x.pc+1 ∧ (y.mem d).toNat = 1 := by
  apply put corpus d 1 _ (root_s4b_not_completed_at _ _ _ h (by simp)) _ (MachineLemmas.root_toNat_one hw)
  rw [root_step_word _ _ _ _ h]
  simp [DynBrooks.step,List.getElem?_map,h,underlying]

theorem put_add (corpus : Corpus) (h : P[x.pc]? = some (.word (.add d i j))) (n : ℕ)
    (hn : (x.mem i).toNat + (x.mem j).toNat = n) (hw : n < 2^w) :
    ∃ y, Sends P corpus (avoids d) x y 1 [] ∧ y.pc = x.pc+1 ∧ (y.mem d).toNat = n :=
  put corpus d _ (root_s4b_step_add _ _ _ _ _ _ h) (root_s4b_not_completed_at _ _ _ h (by simp)) _
    (by rw [MachineLemmas.root_toNat_add_of_lt _ _ (by omega),hn])

theorem put_zero (corpus : Corpus) (h : P[x.pc]? = some (.word (.sub d i i))) :
    ∃ y, Sends P corpus (avoids d) x y 1 [] ∧ y.pc = x.pc+1 ∧ (y.mem d).toNat = 0 :=
  put corpus d _ (root_s4b_step_sub _ _ _ _ _ _ h) (root_s4b_not_completed_at _ _ _ h (by simp)) _
    (by rw [MachineLemmas.root_toNat_sub_of_le _ _ le_rfl,Nat.sub_self])

theorem put_len (corpus : Corpus) (h : P[x.pc]? = some (.length d i)) (p : Word)
    (hp : wordAt corpus (x.mem i).toNat = p) (hw : p.length < 2^w) :
    ∃ y, Sends P corpus (avoids d) x y 1 [] ∧ y.pc = x.pc+1 ∧ (y.mem d).toNat = p.length := by
  apply put corpus d _ (root_step_length P corpus x _ _ h)
  · rintro ⟨_,j,hj⟩;simp [h] at hj
  · simp [hp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hw]

theorem put_lce (corpus : Corpus) (h : P[x.pc]? = some (.lce d i 16 j 16)) (r p : Word)
    (hr : wordAt corpus (x.mem i).toNat = r) (hp : wordAt corpus (x.mem j).toNat = p)
    (h0 : (x.mem 16).toNat = 0) (hw : p.length < 2^w) :
    ∃ y, Sends P corpus (avoids d) x y 1 [] ∧ y.pc = x.pc+1 ∧ (y.mem d).toNat = lcp r p := by
  apply put corpus d _ (root_step_lce P corpus x _ _ _ _ _ h)
  · rintro ⟨_,k,hk⟩;simp [h] at hk
  · simp [hr,hp,h0,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ((root_lcp_le_right r p).trans_lt hw)]

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open ErrataDivergence

variable {P : OracleProgram} {x : Config w} {b : ℕ}

theorem constants (corpus : Corpus) (hP : placed P b (initCode b))
    (pc : x.pc = b) (hw : 4 < 2^w) :
    ∃ y, Sends P corpus initKeep x y 4 [] ∧ y.pc = b+4 ∧ hasConst y := by
  obtain ⟨s,hs,ps,s5⟩ := put_one (P := P) (x := x) (d := 5) corpus (by omega)
    (by rw [pc];exact hP 0 (by simp [initCode]))
  obtain ⟨t,ht,pt,t6⟩ := put_add (P := P) (x := s) (d := 6) (i := 5) (j := 5) corpus
    (by rw [ps,pc];exact hP 1 (by simp [initCode])) 2 (by omega) (by omega)
  have t5 : (t.mem 5).toNat = 1 := by rw [ht.root_last.2 5 (by simp [avoids]),s5]
  obtain ⟨u,hu,pu,u7⟩ := put_add (P := P) (x := t) (d := 7) (i := 6) (j := 5) corpus
    (by rw [pt,ps,pc];exact hP 2 (by simp [initCode])) 3 (by omega) (by omega)
  have u5 : (u.mem 5).toNat = 1 := by rw [hu.root_last.2 5 (by simp [avoids]),t5]
  obtain ⟨v,hv,pv,v8⟩ := put_add (P := P) (x := u) (d := 8) (i := 7) (j := 5) corpus
    (by rw [pu,pt,ps,pc];exact hP 3 (by simp [initCode])) 4 (by omega) hw
  refine ⟨v,?_,by rw [pv,pu,pt,ps,pc],?_⟩
  · have h (j : ℕ) (hj : 5 ≤ j) (hj' : j ≤ 8) : ∀ i, initKeep i → avoids j i := by
      unfold initKeep avoids;intros;omega
    exact (((hs.root_weaken (h 5 (by decide) (by decide)) le_rfl).root_chain
      (ht.root_weaken (h 6 (by decide) (by decide)) le_rfl)).root_chain
      (hu.root_weaken (h 7 (by decide) (by decide)) le_rfl)).root_chain
      (hv.root_weaken (h 8 (by decide) (by decide)) le_rfl)
  · intro d hd hd'
    rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl|rfl|rfl|rfl
    · change (v.mem 5).toNat = 1
      rw [hv.root_last.2 5 (by simp [avoids]),u5]
    · change (v.mem 6).toNat = 2
      rw [hv.root_last.2 6 (by simp [avoids]),hu.root_last.2 6 (by simp [avoids]),t6]
    · change (v.mem 7).toNat = 3
      rw [hv.root_last.2 7 (by simp [avoids]),u7]
    · exact v8

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open ErrataDivergence

variable {P : OracleProgram} {x y : Config w} {b : ℕ}

theorem keepCut_constants {corpus : Corpus} {l : ℕ} {K : ℕ → Prop} (h : Sends P corpus K x y l [])
    (hk : ∀ i, 5 ≤ i → i ≤ 8 → K i) (hx : hasConst x) : hasConst y := by
  intro d hd hd'
  rw [h.root_last.2 (4+d) (hk _ (by omega) (by omega))]
  exact hx d hd hd'

theorem raw_lce (corpus : Corpus) (hP : placed P b (initCode b))
    (pc : x.pc = b+4) (pat r : Word) (hw : pat.length < 2^w)
    (hpat : wordAt corpus (x.mem 13).toNat = pat)
    (href : wordAt corpus (x.mem 14).toNat = r) (hc : hasConst x) :
    ∃ y, Sends P corpus keepOrig x y 3 [] ∧ y.pc = b+7 ∧ hasConst y ∧
      (y.mem 11).toNat = pat.length ∧ (y.mem 2).toNat = lcp r pat ∧ (y.mem 16).toNat = 0 := by
  obtain ⟨s,hs,ps,s0⟩ := put_zero (P := P) (x := x) (d := 16) (i := 1) corpus
    (by rw [pc];exact hP 4 (by simp [initCode]))
  have hp : wordAt corpus (s.mem 13).toNat = pat := by rw [hs.root_last.2 13 (by simp [avoids]),hpat]
  obtain ⟨t,ht,pt,t11⟩ := put_len (P := P) (x := s) (d := 11) (i := 13) corpus
    (by rw [ps,pc];exact hP 5 (by simp [initCode])) pat hp hw
  have t0 : (t.mem 16).toNat = 0 := by rw [ht.root_last.2 16 (by simp [avoids]),s0]
  obtain ⟨u,hu,pu,u2⟩ := put_lce (P := P) (x := t) (d := 2) (i := 14) (j := 13) corpus
    (by rw [pt,ps,pc];exact hP 6 (by simp [initCode])) r pat
    (by rw [ht.root_last.2 14 (by simp [avoids]),hs.root_last.2 14 (by simp [avoids]),href])
    (by rw [ht.root_last.2 13 (by simp [avoids]),hp]) t0 hw
  refine ⟨u,?_,by rw [pu,pt,ps,pc],?_,by rw [hu.root_last.2 11 (by simp [avoids]),t11],u2,
    by rw [hu.root_last.2 16 (by simp [avoids]),t0]⟩
  · exact ((hs.root_weaken (T := keepOrig) (by unfold keepOrig avoids;intros;omega) le_rfl).root_chain
      (ht.root_weaken (by unfold keepOrig avoids;intros;omega) le_rfl)).root_chain
      (hu.root_weaken (by unfold keepOrig avoids;intros;omega) le_rfl)
  · exact keepCut_constants hu (by unfold avoids;intros;omega)
      (keepCut_constants ht (by unfold avoids;intros;omega)
        (keepCut_constants hs (by unfold avoids;intros;omega) hc))

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open ErrataDivergence

variable {P : OracleProgram} {x : Config w} {b : ℕ}

theorem clamp (corpus : Corpus) (hP : placed P b (initCode b))
    (pc : x.pc = b+7) (hw : 1 ≤ w)
    (hl : (x.mem 15).toNat < 2^(w-1)) (hr : (x.mem 2).toNat < 2^(w-1))
    (h0 : (x.mem 16).toNat = 0) :
    ∃ y, Sends P corpus keepCut x y 3 [] ∧ y.pc = b+11 ∧
      (y.mem 2).toNat = min (x.mem 15).toNat (x.mem 2).toNat := by
  have ha : P[x.pc]? = some (.word (.sub 4 15 2)) := by
    rw [pc];exact hP 7 (by simp [initCode])
  obtain ⟨u,hu,pu,mu⟩ := root_sub_pair (x := x) corpus ha
  have hu' : Sends P corpus keepCut x u 1 [] := hu.root_weaken
    (by unfold keepCut keepOrig keepPair;intros;omega) le_rfl
  have hb : P[u.pc]? = some (.word (.bltz 4 (b+10))) := by
    rw [pu,pc];exact hP 8 (by simp [initCode])
  rcases lt_or_ge (x.mem 15).toNat (x.mem 2).toNat with lt|ge
  · let v := {u with pc := b+10}
    have hv : Sends P corpus keepCut u v 1 [] :=
      (root_takeMove (x := u) corpus hb (by rw [mu];exact root_s4b_msb_sub_lt _ _ hw lt hr)).root_sends
        (fun _ _ => rfl)
    have heq : (v.mem 15).toNat + (v.mem 16).toNat = (x.mem 15).toNat := by
      dsimp [v]
      rw [hu.root_last.2 15 (by simp [keepPair]),hu.root_last.2 16 (by simp [keepPair]),h0,Nat.add_zero]
    obtain ⟨z,hz,pz,z2⟩ := put_add (P := P) (x := v) (d := 2) (i := 15) (j := 16) corpus
      (hP 10 (by simp [initCode])) _ heq (x.mem 15).isLt
    rw [min_eq_left lt.le]
    exact ⟨z,(hu'.root_chain hv).root_chain (hz.root_weaken
      (by unfold keepCut keepOrig avoids;intros;omega) le_rfl),pz,z2⟩
  · let v := {u with pc := u.pc+1}
    have hv : Sends P corpus keepCut u v 1 [] :=
      (root_fallMove (x := u) corpus hb (by rw [mu];exact root_s4b_msb_sub_ge _ _ ge hl)).root_sends
        (fun _ _ => rfl)
    have hj : P[v.pc]? = some (.word (.jmp (b+11))) := by
      change P[u.pc+1]? = _
      rw [pu,pc];exact hP 9 (by simp [initCode])
    have hz := (root_jumpMove (x := v) corpus hj).root_sends (K := keepCut) (fun _ _ => rfl)
    rw [min_eq_right ge]
    exact ⟨_,(hu'.root_chain hv).root_chain hz,rfl,congrArg BitVec.toNat (hu.root_last.2 2 (by simp [keepPair]))⟩

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open ErrataDivergence
open ErrataBuckets

variable {P : OracleProgram} {x : Config w} {b : ℕ}

theorem prepare (corpus : Corpus) (hP : placed P b (initCode b)) (pc : x.pc = b)
    (db : List Entry) (pat : Word) (hw : 1 ≤ w) (hw' : 4 < 2^w)
    (hp : pat.length < 2^(w-1)) (hr : (Fast.ref db).length < 2^(w-1))
    (hpat : wordAt corpus (x.mem 13).toNat = pat)
    (href : (wordAt corpus (x.mem 14).toNat).take (Fast.ref db).length = Fast.ref db)
    (hlen : (x.mem 15).toNat = (Fast.ref db).length) :
    ∃ y, Sends P corpus keepOrig x y 10 [] ∧ y.pc = b+11 ∧
      Ready y.mem (Fast.cut db pat) y ∧ (y.mem 11).toNat = pat.length := by
  obtain ⟨s,hs,ps,cs⟩ := constants corpus hP pc hw'
  let r := wordAt corpus (x.mem 14).toNat
  have hfull := root_s4b_pow_half hw
  have hpat' : wordAt corpus (s.mem 13).toNat = pat := by
    rw [hs.root_last.2 13 (by simp [initKeep]),hpat]
  have hr' : wordAt corpus (s.mem 14).toNat = r := by
    rw [hs.root_last.2 14 (by simp [initKeep])]
  obtain ⟨t,ht,pt,ct,t11,t2,t16⟩ := raw_lce corpus hP ps pat r (by omega) hpat' hr' cs
  have t15 : (t.mem 15).toNat = (Fast.ref db).length := by
    rw [ht.root_last.2 15 (by simp [keepOrig]),hs.root_last.2 15 (by simp [initKeep]),hlen]
  obtain ⟨u,hu,pu,u2⟩ := clamp (x := t) corpus hP pt hw
    (by rw [t15];exact hr) (by rw [t2];exact (root_lcp_le_right _ _).trans_lt hp) t16
  have hc : hasConst u :=
    keepCut_constants hu (by unfold keepCut;intros;omega) ct
  have hs' := hs.root_weaken (T := keepOrig) (by unfold initKeep keepOrig;intros;omega) le_rfl
  have hu' := hu.root_weaken (T := keepOrig) (fun _ h => .inl h) le_rfl
  refine ⟨u,(hs'.root_chain ht).root_chain hu',pu,⟨?_,hc,fun _ _ => rfl⟩,?_⟩
  · rw [u2,t15,t2,← root_lcp_take]
    exact congrArg (fun s => lcp s pat) href
  · rw [hu.root_last.2 11 (by simp [keepCut]),t11]

theorem root_ref (corpus : Corpus) (db : Dictionary) :
    let xs := entries corpus db
    ∃ h, (db = [] ∧ h = 0 ∨ ∃ i, (i,h) ∈ db) ∧
      (wordAt corpus h).take (Fast.ref xs).length = Fast.ref xs := by
  intro xs
  by_cases hh : db = []
  · refine ⟨0,.inl ⟨hh,rfl⟩,?_⟩
    subst db;rfl
  have hxs : xs.map Prod.snd ≠ [] := by simp [xs,entries,hh]
  obtain ⟨v,hv,he⟩ := MajorityReference.root_heavy_prefix hxs
  obtain ⟨e,he',rfl⟩ := List.mem_map.mp hv
  obtain ⟨⟨id,h⟩,hh,rfl⟩ := List.mem_map.mp he'
  refine ⟨h,.inr ⟨id,hh⟩,?_⟩
  obtain ⟨t,ht⟩ := he
  change Fast.ref xs ++ t = wordAt corpus h at ht
  rw [← ht]
  simp

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open ErrataDivergence
open ErrataBuckets
open WeightedGroups S2

variable {P : OracleProgram} {x : Config w} {p b exit : ℕ}

theorem root_embed (before after : OracleProgram) (exit : ℕ) :
    placed (before ++ rootCode before.length exit ++ after)
      before.length (rootCode before.length exit) := by
  intro i hi
  rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_eq_getElem hi]

theorem root_parts (hP : placed P b (rootCode b exit)) :
    placed P b (initCode b) ∧ s4b_AtO P (b+11) (directCode (b+11) exit) := by
  unfold rootCode at hP
  constructor
  · intro i hi
    exact (hP i (by simp;omega)).trans (by rw [List.getElem_append_left hi])
  · intro i hi
    have h := hP ((initCode b).length+i) (by simp;omega)
    rw [List.getElem_append_right (by omega),← Nat.add_assoc] at h
    simpa only [Nat.add_sub_cancel_left,List.getElem_map,show (initCode b).length = 11 by rfl] using h

theorem root_run (corpus : Corpus) (hP : placed P b (rootCode b exit))
    (db : List Entry) (pat : Word) (off : ℕ)
    (hw : 1 ≤ w) (hp : 128 ≤ p) (hs : p + (10*db.length+5) ≤ 2^w)
    (hbase : off + db.length < 2^(w-1))
    (hlen : pat.length < 2^(w-1)) (href : (Fast.ref db).length < 2^(w-1))
    (hpc : x.pc = b) (hptr : (x.mem 1).toNat = p)
    (h12 : (x.mem 12).toNat = off+db.length)
    (h13 : wordAt corpus (x.mem 13).toNat = pat)
    (h14 : (wordAt corpus (x.mem 14).toNat).take (Fast.ref db).length = Fast.ref db)
    (h15 : (x.mem 15).toNat = (Fast.ref db).length)
    (ht : Tape x.mem p (tapeOf w p off (weights (Fast.groups db)))) :
    ∃ y, Sends P corpus rootKeep x y (9*Fast.depth db.length+32)
      (encode (shiftBy off (Fast.primary db pat))) ∧ y.pc = exit := by
  obtain ⟨hinit,hmain⟩ := root_parts hP
  obtain ⟨u,hu,pu,ru,u11⟩ := prepare (x := x) corpus hinit hpc db pat hw
    (by omega) hlen href h13 h14 h15
  have hpu : (u.mem 1).toNat = p := by rw [hu.root_last.2 1 (by simp [keepOrig]),hptr]
  have hu12 : (u.mem 12).toNat = off+db.length := by rw [hu.root_last.2 12 (by simp [keepOrig]),h12]
  have ht' : Tape u.mem p (tapeOf w p off (weights (Fast.groups db))) := by
    intro i hi
    rw [hu.root_last.2 _ (by unfold keepOrig;omega)]
    exact ht i hi
  obtain ⟨v,hv,pv⟩ := DynApproxIdx.Main.static_errata_native_primary.2 P corpus (b+11) exit hmain db pat off w p u hw hp hs hbase hlen href pu ru hpu u11 hu12 ht'
  have hu' := hu.root_weaken (T := rootKeep) (by unfold rootKeep keepOrig;intros;omega) le_rfl
  have hv' := hv.root_weaken (T := rootKeep) (by unfold rootKeep protectedCell;intros;omega) le_rfl
  exact ⟨v,(hu'.root_chain hv').root_weaken (fun _ h => h) (by omega),pv⟩

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

open DynApproxIdx.Main DynApproxIdx.Main.StaticErrataOracleIndex
open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.StaticRank
open DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.StaticErrataOracleIndex.S2
open DynBrooks (Config)

theorem solution :
  (∀ (before after : OracleProgram) (exit : ℕ),
    placed (before ++ rootCode before.length exit ++ after)
      before.length (rootCode before.length exit)) ∧
  (∀ (corpus : Corpus) (db : Dictionary),
    let xs := entries corpus db
    ∃ h, (db = [] ∧ h = 0 ∨ ∃ i, (i,h) ∈ db) ∧
      (wordAt corpus h).take (Fast.ref xs).length = Fast.ref xs) ∧
  (∀ (P : OracleProgram) (corpus : Corpus) (b exit : ℕ),
    placed P b (rootCode b exit) →
    ∀ (db : List Entry) (pat : Word) (off w p : ℕ) (x : Config w),
    1 ≤ w → 128 ≤ p → p + (10*db.length+5) ≤ 2^w →
    off + db.length < 2^(w-1) → pat.length < 2^(w-1) → (Fast.ref db).length < 2^(w-1) →
    x.pc = b → (x.mem 1).toNat = p → (x.mem 12).toNat = off+db.length →
    wordAt corpus (x.mem 13).toNat = pat →
    (wordAt corpus (x.mem 14).toNat).take (Fast.ref db).length = Fast.ref db →
    (x.mem 15).toNat = (Fast.ref db).length →
    Tape x.mem p (tapeOf w p off (weights (Fast.groups db))) →
    ∃ y, Sends P corpus rootKeep x y (9*Fast.depth db.length+32)
      (encode (shiftBy off (Fast.primary db pat))) ∧ y.pc = exit) := by
  refine ⟨root_embed,root_ref,?_⟩
  intro P corpus b exit code db pat off w p x hw hp hs hb hl hr pc ptr endp h13 h14 h15 ht
  exact root_run corpus code db pat off hw hp hs hb hl hr pc ptr endp h13 h14 h15 ht
