-- Prove2me | solution 1 for HKOT23.FiniteDecoder.offset_word_columns
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T10:12:51.017638+00:00
-- url     : https://prove2.me/submissions/a95ef11e-925f-4fec-b945-452d0cc62916

import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Mathlib
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic

set_option autoImplicit false
set_option linter.all false

open Section5Verified.HermiteArithmetic

private theorem agg_run_append (u : ℕ → ℤ) (a b : List Instruction) :
    run u (a++b) = run (run u a) b := by simp [run,List.foldl_append]

private theorem agg_safe_append (w : ℕ) (u : ℕ → ℤ) (a b : List Instruction) :
    safe w u (a++b) ↔ safe w u a ∧ safe w (run u a) b := by
  induction a generalizing u with
  | nil => simp [safe,run]
  | cons i is ih =>
    change i.op.fits w u ∧ safe w (i.step u) (is++b) ↔
      (i.op.fits w u ∧ safe w (i.step u) is) ∧ safe w (run (i.step u) is) b
    rw [ih,and_assoc]

private theorem sum_schedule (xs : List ℕ) (r init w M A : ℕ)
    (hx : ∀ i ∈ xs, i < r) (hi : init < r) (hfit : A+xs.length*M < 2^w) :
    ∃ (code : List Instruction) (out : ℕ), code.length = xs.length ∧ out < r+xs.length ∧
      ∀ u : ℕ → ℤ, (u init).natAbs ≤ A → (∀ i ∈ xs, (u i).natAbs ≤ M) →
        safe w u code ∧ (∀ i<r, run u code i = u i) ∧
        run u code out = u init+(xs.map u).sum ∧ (run u code out).natAbs ≤ A+xs.length*M := by
  induction xs generalizing r init A with
  | nil =>
    refine ⟨[],init,rfl,by simpa using hi,fun u hu _ => ?_⟩
    exact ⟨trivial,fun _ _ => rfl,by simp [run],by simpa [run] using hu⟩
  | cons i xs ih =>
    have hir := hx i (by simp)
    let step : Instruction := ⟨.add init i,r⟩
    obtain ⟨tail,out,hlen,hout,hsem⟩ := ih (r+1) r (A+M)
      (fun j hj => (hx j (List.mem_cons_of_mem _ hj)).trans_le (Nat.le_succ r))
      (by omega) (by simp [List.length_cons,Nat.succ_mul] at hfit; omega)
    refine ⟨step::tail,out,by simp [hlen],by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hout,?_⟩
    intro u hu hb
    let v := step.step u
    have H (j : ℕ) (hj : j < r) : v j = u j := Function.update_of_ne (Nat.ne_of_lt hj) ..
    have hc : v r = u init+u i := Function.update_self ..
    have hM := hb i (by simp)
    have hval : (v r).natAbs ≤ A+M := by
      rw [hc]
      exact (Int.natAbs_add_le ..).trans (Nat.add_le_add hu hM)
    obtain ⟨hv,hkeep,hr,hB⟩ := hsem v hval (fun j hj => by
      rw [H _ (hx _ (List.mem_cons_of_mem _ hj))]
      exact hb _ (List.mem_cons_of_mem _ hj))
    refine ⟨⟨?_,hv⟩,fun j hj => (hkeep _ (by omega)).trans (H _ hj), ?_,?_⟩
    · change (u init).natAbs+(u i).natAbs < 2^w
      simp only [List.length_cons,Nat.succ_mul] at hfit
      omega
    · change run v tail out = _
      rw [hr,hc,List.map_cons,List.sum_cons,add_assoc]
      have E : xs.map v = xs.map u := List.map_congr_left
        (fun j hj => H _ (hx _ (List.mem_cons_of_mem _ hj)))
      rw [E]
    · change (run v tail out).natAbs ≤ _ 
      simpa [List.length_cons,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hB

private theorem run_append' (u : ℕ → ℤ) (a b : List Instruction) :
    run u (a++b) = run (run u a) b := by simp [run,List.foldl_append]

private theorem safe_append' (w : ℕ) (u : ℕ → ℤ) (a b : List Instruction) :
    safe w u (a++b) ↔ safe w u a ∧ safe w (run u a) b := by
  induction a generalizing u with
  | nil => simp [safe,run]
  | cons i is ih =>
    change i.op.fits w u ∧ safe w (i.step u) (is++b) ↔
      (i.op.fits w u ∧ safe w (i.step u) is) ∧ safe w (run (i.step u) is) b
    rw [ih,and_assoc]

private theorem compose_traces {α β : Type*} (tasks : List α) (r w : ℕ) (cost : α → ℕ)
    (Valid : (ℕ → ℤ) → Prop) (value : α → (ℕ → ℤ) → β → ℤ)
    (hValid : ∀ (u v : ℕ → ℤ), (∀ i < r, v i = u i) → Valid u → Valid v)
    (hvalue : ∀ a (u v : ℕ → ℤ), (∀ i < r, v i = u i) → value a v = value a u)
    (hTask : ∀ a ∈ tasks, ∀ start, r ≤ start →
      ∃ (code : List Instruction) (out : β → ℕ),
        code.length ≤ cost a ∧ (∀ b, out b < start+code.length) ∧
        ∀ u, Valid u → safe w u code ∧ (∀ i < start, run u code i = u i) ∧
          ∀ b, run u code (out b) = value a u b) :
    ∃ (code : List Instruction) (out : α → β → ℕ),
      code.length ≤ (tasks.map cost).sum ∧
      (∀ a ∈ tasks, ∀ b, out a b < r+code.length) ∧
      ∀ u, Valid u → safe w u code ∧ (∀ i < r, run u code i = u i) ∧
        ∀ a ∈ tasks, ∀ b, run u code (out a b) = value a u b := by
  classical
  have H (start : ℕ) (hstart : r ≤ start) :
      ∃ (code : List Instruction) (out : α → β → ℕ),
        code.length ≤ (tasks.map cost).sum ∧
        (∀ a ∈ tasks, ∀ b, out a b < start+code.length) ∧
        ∀ u, Valid u → safe w u code ∧ (∀ i < start, run u code i = u i) ∧
          ∀ a ∈ tasks, ∀ b, run u code (out a b) = value a u b := by
    induction tasks generalizing start with
    | nil =>
      exact ⟨[],fun _ _ => 0,by simp,by simp,fun _ _ => ⟨trivial,fun _ _ => rfl,by simp⟩⟩
    | cons a ts ih =>
      have hin : a ∈ a::ts := by simp
      obtain ⟨head,headOut,headCost,headAddr,headSpec⟩ := hTask a hin start hstart
      let mid := start+head.length
      obtain ⟨tail,tailOut,tailCost,tailAddr,tailSpec⟩ := ih
        (fun a ha => hTask a (List.mem_cons_of_mem _ ha)) mid (by dsimp [mid]; omega)
      let out (c : α) (b : β) := if c = a then headOut b else tailOut c b
      have hlen : (head++tail).length = head.length+tail.length := List.length_append ..
      refine ⟨head++tail,out,?_,?_,?_⟩
      · rw [hlen]
        exact Nat.add_le_add headCost tailCost
      · intro c hc b
        by_cases H : c = a
        · rw [show out c b = headOut b by simp [out,H],hlen,← Nat.add_assoc]
          exact (headAddr b).trans_le (Nat.le_add_right ..)
        · rw [show out c b = tailOut c b by simp [out,H],hlen,← Nat.add_assoc]
          exact tailAddr c ((List.mem_cons.mp hc).resolve_left H) b
      · intro u hu
        let v := run u head
        obtain ⟨hh,hkeep,hread⟩ := headSpec u hu
        have hscope (i : ℕ) (hi : i < r) : v i = u i := hkeep i (hi.trans_le hstart)
        obtain ⟨ht,htkeep,htread⟩ := tailSpec v (hValid u v hscope hu)
        rw [safe_append',run_append']
        refine ⟨⟨hh,ht⟩,fun i hi => (htkeep i (by dsimp [mid]; omega)).trans (hkeep i hi),?_⟩
        intro c hc b
        by_cases H : c = a
        · subst c
          rw [show out a b = headOut b by simp [out],htkeep _ (headAddr b)]
          exact hread b
        · rw [show out c b = tailOut c b by simp [out,H],
            htread c ((List.mem_cons.mp hc).resolve_left H) b,hvalue c u v hscope]
  exact H r le_rfl

private theorem compile_score (xs : List ℕ) (r zero M w : ℕ) (hz : zero < r)
    (hx : ∀ i ∈ xs, i < r) (hfit : xs.length*(M*M) < 2^w) :
    ∃ (code : List Instruction) (out : ℕ), code.length ≤ 2*xs.length ∧ out < r+code.length ∧
      ∀ u : ℕ → ℤ, u zero = 0 → (∀ i ∈ xs, (u i).natAbs ≤ M) →
        safe w u code ∧ (∀ i < r, run u code i = u i) ∧
        run u code out = (xs.map (fun i => (u i)^2)).sum ∧
        (run u code out).natAbs ≤ xs.length*(M*M) := by
  classical
  by_cases hempty : xs = []
  · subst xs
    exact ⟨[],zero,Nat.zero_le _,by simpa using hz,fun u H _ =>
      ⟨trivial,fun _ _ => rfl,by simpa [run] using H,by simp [run,H]⟩⟩
  let val (i : ℕ) (u : ℕ → ℤ) (_ : Unit) := (u (min i (r-1)))^2
  obtain ⟨squares,src,hslen,hsrc,hs⟩ := compose_traces (β := Unit) xs r w (fun _ => 1)
    (fun u => ∀ i ∈ xs, (u i).natAbs ≤ M) val
    (by intro u v H hh i hi; rw [H _ (hx _ hi)]; exact hh _ hi)
    (by
      intro i u v H
      funext j
      have h : min i (r-1) < r := (min_le_right ..).trans_lt (by omega)
      simp [val,H _ h])
    (by
      intro i hi top htop
      let code : List Instruction := [⟨.mul i i,top⟩]
      have h' : M*M < 2^w := by
        have hh : 1 ≤ xs.length := List.length_pos_iff.mpr hempty
        exact (Nat.le_mul_of_pos_left _ hh).trans_lt hfit
      refine ⟨code,fun _ => top,by simp [code],by simp [code],?_⟩
      intro u H
      have B := Nat.mul_le_mul (H _ hi) (H _ hi)
      refine ⟨⟨B.trans_lt h',trivial⟩,fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) ..,?_⟩
      intro _
      change Function.update u top (u i*u i) top = _
      rw [Function.update_self]
      simp [val,pow_two,min_eq_left (show i ≤ r-1 by have := hx i hi; omega)])
  let start := r+squares.length
  let accum := xs.map fun i => src i ()
  have ha (j : ℕ) (hj : j ∈ accum) : j < start := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact hsrc i hi ()
  obtain ⟨sum,result,hsize,hresult,hsem⟩ := sum_schedule accum start zero w (M*M) 0 ha
    (hz.trans_le (Nat.le_add_right ..)) (by simpa [accum] using hfit)
  have hlo : (squares++sum).length ≤ 2*xs.length := by
    rw [List.length_append,hsize]
    have H : (xs.map (fun _ => (1:ℕ))).sum = xs.length := by
      induction xs <;> simp [*,Nat.add_comm]
    have hlen : squares.length ≤ xs.length := hslen.trans_eq H
    simpa [accum,two_mul] using Nat.add_le_add_right hlen xs.length
  refine ⟨squares++sum,result,hlo,?_,?_⟩
  · simpa [List.length_append,start,hsize,Nat.add_assoc] using hresult
  intro u hzero hb
  obtain ⟨hsc,hkeep,hread⟩ := hs u hb
  let v := run u squares
  have E (i : ℕ) (hi : i ∈ xs) : v (src i ()) = (u i)^2 := by simpa [val,min_eq_left (show i ≤ r-1 by have := hx i hi; omega)] using hread i hi ()
  have VB : ∀ i ∈ accum, (v i).natAbs ≤ M*M := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    rw [E _ hj,pow_two,Int.natAbs_mul]
    exact Nat.mul_le_mul (hb _ hj) (hb _ hj)
  have H0 : v zero = 0 := (hkeep _ hz).trans hzero
  obtain ⟨hss,hpres,H,BB⟩ := hsem v (by simp [H0]) VB
  have Hmap : accum.map v = xs.map (fun i => (u i)^2) := by
    rw [List.map_map]
    exact List.map_congr_left (fun i hi => E i hi)
  rw [agg_safe_append,agg_run_append]
  exact ⟨⟨hsc,hss⟩,fun i hi => (hpres _ (hi.trans_le (Nat.le_add_right ..))).trans (hkeep _ hi),
    by simpa [H0,Hmap] using H,by simpa [accum] using BB⟩

private theorem cmp_run_append (u : ℕ → ℤ) (a b : List Instruction) :
    run u (a++b) = run (run u a) b := by simp [run,List.foldl_append]

private theorem cmp_safe_append (w : ℕ) (u : ℕ → ℤ) (a b : List Instruction) :
    safe w u (a++b) ↔ safe w u a ∧ safe w (run u a) b := by
  induction a generalizing u with
  | nil => simp [safe,run]
  | cons i is ih =>
    change i.op.fits w u ∧ safe w (i.step u) (is++b) ↔
      (i.op.fits w u ∧ safe w (i.step u) is) ∧ safe w (run (i.step u) is) b
    rw [ih,and_assoc]

private theorem selection_family {p : ℕ} (a : ℕ) (x y : Fin p → ℕ) (r w : ℕ)
    (ha : a < r) (hx : ∀ i, x i < r) (hy : ∀ i, y i < r) :
    ∃ (code : List Instruction) (out : Fin p → ℕ), code.length = p ∧ (∀ i, out i < r+p) ∧
      ∀ u, safe w u code ∧ (∀ j < r, run u code j = u j) ∧
        ∀ i, run u code (out i) = if u a < 0 then u (x i) else u (y i) := by
  induction p generalizing r with
  | zero =>
    exact ⟨[],Fin.elim0,rfl,fun i => Fin.elim0 i,fun _ => ⟨trivial,fun _ _ => rfl,fun i => Fin.elim0 i⟩⟩
  | succ p ih =>
    let head : Instruction := ⟨.select a (x 0) (y 0),r⟩
    obtain ⟨tail,out,hlen,hout,h⟩ := ih (fun i => x i.succ) (fun i => y i.succ) (r+1)
      (by omega) (fun i => (hx i.succ).trans_le (Nat.le_succ r))
      (fun i => (hy i.succ).trans_le (Nat.le_succ r))
    let dst : Fin (p+1) → ℕ := Fin.cons r out
    refine ⟨head::tail,dst,by simp [hlen],?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [dst]
      · simpa [dst,Nat.add_assoc,Nat.add_comm 1] using hout j
    intro u
    let v := head.step u
    have H (i : ℕ) (hi : i < r) : v i = u i :=
      Function.update_of_ne (Nat.ne_of_lt hi) ..
    obtain ⟨hs,hkeep,hread⟩ := h v
    refine ⟨⟨trivial,hs⟩,fun i hi => (hkeep i (hi.trans_le (Nat.le_succ r))).trans (H i hi),?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change run v tail r = _
      rw [hkeep _ (Nat.lt_succ_self _)]
      exact Function.update_self ..
    · change run v tail (out j) = _
      rw [hread,H _ ha,H _ (hx _), H _ (hy _)]

private theorem choose_winner (p : ℕ) (start : ℕ × (Fin p → ℕ))
    (columns : List (ℕ × (Fin p → ℕ))) (r M w : ℕ)
    (hstart : start.1 < r ∧ ∀ i, start.2 i < r)
    (hcol : ∀ col ∈ columns, col.1 < r ∧ ∀ i, col.2 i < r)
    (hfit : 2*M < 2^w) :
    ∃ (code : List Instruction) (out : Fin p → ℕ),
      code.length = (p+3)*columns.length ∧ (∀ i, out i < r+code.length) ∧
      ∀ u : ℕ → ℤ, (u start.1).natAbs ≤ M → (∀ c ∈ columns, (u c.1).natAbs ≤ M) →
        safe w u code ∧ (∀ i < r, run u code i = u i) ∧
        ∃ best ∈ start::columns, (∀ c ∈ start::columns, u c.1 ≤ u best.1) ∧
          ∀ i, run u code (out i) = u (best.2 i) := by
  classical
  induction columns generalizing r start with
  | nil =>
    refine ⟨[],start.2,rfl,by simpa using hstart.2,fun u _ _ => ⟨trivial,fun _ _ => rfl,
      start,by simp,by simp,fun _ => rfl⟩⟩
  | cons cand cs ih =>
    have hc := hcol cand (by simp)
    let cmp : List Instruction := [⟨.neg cand.1,r⟩,⟨.add start.1 r,r+1⟩]
    let xv : Fin (p+1) → ℕ := Fin.cons cand.1 cand.2
    let yv : Fin (p+1) → ℕ := Fin.cons start.1 start.2
    have hX (i) : xv i < r+2 := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hc.1.trans_le (Nat.le_add_right ..)
      · exact (hc.2 _).trans_le (Nat.le_add_right ..)
    have hY (i) : yv i < r+2 := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hstart.1.trans_le (Nat.le_add_right ..)
      · exact (hstart.2 _).trans_le (Nat.le_add_right ..)
    obtain ⟨select,tag,hsel,htg,hselect⟩ :=
      selection_family (r+1) xv yv (r+2) w (by omega) hX hY
    let prior := r+(p+3)
    let chosen := (tag 0, fun i : Fin p => tag i.succ)
    have next : chosen.1 < prior ∧ ∀ i, chosen.2 i < prior :=
      ⟨by have := htg 0; dsimp [chosen,prior]; omega,
        fun i => by have := htg i.succ; dsimp [chosen,prior]; omega⟩
    obtain ⟨tail,out,hlen,hout,htail⟩ := ih chosen prior next
      (fun c hm => by
        obtain ⟨h₁,h₂⟩ := hcol c (List.mem_cons_of_mem _ hm)
        exact ⟨h₁.trans_le (Nat.le_add_right ..),fun j => (h₂ j).trans_le (Nat.le_add_right ..)⟩)
    have code_len : (cmp++select++tail).length = (p+3)*(cand::cs).length := by
      simp only [List.length_append,hsel,hlen,List.length_cons,Nat.mul_succ]
      change 2+(p+1)+(p+3)*cs.length = _
      omega
    refine ⟨cmp++select++tail,out,code_len,?_,?_⟩
    · intro i
      have E := hout i
      rw [code_len, List.length_cons,Nat.mul_succ,← hlen]
      dsimp [prior] at E
      omega
    · intro u hs hu
      let v := run u cmp
      have hv (i : ℕ) (hi : i < r) : v i = u i := by
        simp (disch := omega) [v,cmp,run,Instruction.step,Operation.eval,Function.update_of_ne]
      have htest : v (r+1) = u start.1 - u cand.1 := by
        simp (disch := omega) [v,cmp,run,Instruction.step,Operation.eval,Function.update_of_ne,sub_eq_add_neg,hstart.1]
      have hcM := hu cand (by simp)
      have hsc : safe w u cmp := by
        simp (disch := omega) [cmp,safe,Instruction.step,Operation.fits,Operation.eval,
          Function.update_of_ne,Int.natAbs_neg,hstart.1]
        omega
      obtain ⟨hss,hpres,hread⟩ := hselect v
      let t := run v select
      have ht (i : ℕ) (hi : i < r) : t i = u i :=
        (hpres i (hi.trans_le (Nat.le_add_right ..))).trans (hv i hi)
      let bestOld := if u start.1 < u cand.1 then cand else start
      have hbestOld : t chosen.1 = u bestOld.1 ∧ ∀ i, t (chosen.2 i) = u (bestOld.2 i) := by
        have subst_value (i : Fin (p+1)) :
            t (tag i) = if u start.1 < u cand.1 then u (xv i) else u (yv i) := by
          have Hx : xv i < r := Fin.cases hc.1 hc.2 i
          have Hy : yv i < r := Fin.cases hstart.1 hstart.2 i
          have E := hread i
          change t (tag i) = _ at E
          simpa only [htest,hv _ Hx,hv _ Hy,sub_neg] using E
        refine ⟨?_,?_⟩
        · rw [show chosen.1 = tag 0 from rfl,subst_value 0]
          split <;> simp [bestOld,xv,yv, *]
        · intro i
          rw [show chosen.2 i = tag i.succ from rfl,subst_value i.succ]
          split <;> simp [bestOld,xv,yv, *]
      have hbest : (u bestOld.1).natAbs ≤ M := by dsimp [bestOld]; split <;> assumption
      have dom : u start.1 ≤ u bestOld.1 ∧ u cand.1 ≤ u bestOld.1 := by
        dsimp only [bestOld]; split <;> constructor <;> omega
      have mono : bestOld = start ∨ bestOld = cand := by dsimp [bestOld]; split <;> simp
      obtain ⟨hts,htk,best,hm,hmax,hout'⟩ := htail t (by rwa [hbestOld.1])
        (fun c hm => by rw [ht _ (hcol c (List.mem_cons_of_mem _ hm)).1]; exact hu c (List.mem_cons_of_mem _ hm))
      simp only [cmp_run_append,cmp_safe_append]
      refine ⟨⟨⟨hsc,hss⟩,hts⟩,fun j hj => (htk _ (by dsimp [prior]; omega)).trans (ht _ hj),?_⟩
      rcases List.mem_cons.mp hm with hm | hm
      · subst best
        refine ⟨bestOld,by rcases mono with H|H <;> simp [H],?_,fun i => (hout' i).trans (hbestOld.2 i)⟩
        intro c hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact dom.1
        rcases List.mem_cons.mp hc' with rfl | hm'
        · exact dom.2
        have H := hmax c (List.mem_cons_of_mem _ hm')
        rwa [ht _ (hcol c (List.mem_cons_of_mem _ hm')).1,hbestOld.1] at H
      · refine ⟨best, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm),?_,?_⟩
        · intro c hc'
          have Hb : t best.1 = u best.1 := ht _ (hcol best (List.mem_cons_of_mem _ hm)).1
          have H := hmax chosen (by simp)
          rw [hbestOld.1,Hb] at H
          rcases List.mem_cons.mp hc' with rfl | hc'
          · exact dom.1.trans H
          rcases List.mem_cons.mp hc' with rfl | hm'
          · exact dom.2.trans H
          have J := hmax c (List.mem_cons_of_mem _ hm')
          rwa [ht _ (hcol c (List.mem_cons_of_mem _ hm')).1,Hb] at J
        · intro i
          exact (hout' i).trans (ht _ ((hcol best (List.mem_cons_of_mem _ hm)).2 i))


theorem solution {d : ℕ} (ar ai : Fin d → ℕ) (r offset M w : ℕ)
    (hoff : offset < r) (ha : ∀ i, ar i < r ∧ ai i < r)
    (hfit : M+2^(w-1) < 2^w) :
    ∃ (code : List Instruction) (ore oim : Fin d → ℕ),
      code.length ≤ 2*d ∧ (∀ i, ore i < r+code.length ∧ oim i < r+code.length) ∧
        ∀ u : ℕ → ℤ, u offset = (2:ℤ)^(w-1) →
          (∀ i, (u (ar i)).natAbs ≤ M ∧ (u (ai i)).natAbs ≤ M) →
          safe w u code ∧ (∀ i < r, run u code i = u i) ∧
          ∀ i, run u code (ore i) = u (ar i)+(2:ℤ)^(w-1) ∧
            run u code (oim i) = u (ai i)+(2:ℤ)^(w-1) := by
  classical
  let tasks := (Finset.univ : Finset (Bool × Fin d)).toList
  let reg (j : Bool × Fin d) : ℕ := if j.1 then ai j.2 else ar j.2
  have above (j : Bool × Fin d) : reg j < r := by
    rcases j with ⟨i,j⟩
    cases i
    · exact (ha j).1
    · exact (ha j).2
  let Valid (u : ℕ → ℤ) := u offset = (2:ℤ)^(w-1) ∧ ∀ j, (u (reg j)).natAbs ≤ M
  let Val (j : Bool × Fin d) (u : ℕ → ℤ) (_ : Unit) : ℤ := u (reg j)+u offset
  obtain ⟨code,out,hlen,hout,hvalid⟩ := compose_traces tasks r w (fun _ => 1) Valid Val
    (by intro u v H hh; simpa only [Valid,H _ hoff,H _ (above _)] using hh)
    (by intro j u v H; funext i; simp only [Val,H _ (above _),H _ hoff])
    (by
      intro j _ r' H
      let code : List Instruction := [⟨.add (reg j) offset,r'⟩]
      have h := (hoff.trans_le H)
      have hr := (above j).trans_le H
      refine ⟨code,fun _ => r',by simp [code],by simp [code],?_⟩
      intro u hu
      refine ⟨?_,?_,?_⟩
      · change (u (reg j)).natAbs+(u offset).natAbs < 2^w ∧ True
        rw [hu.1,Int.natAbs_pow]
        exact ⟨(Nat.add_le_add_right (hu.2 j) _).trans_lt hfit,trivial⟩
      · intro i hi
        have hn : i ≠ r' := by omega
        simp [code,run,Instruction.step,Function.update_of_ne hn]
      · intro i
        simp [code,run,Instruction.step,Operation.eval,Val])
  refine ⟨code,fun i => out (false,i) (),fun i => out (true,i) (),?_,?_,?_⟩
  · simpa [tasks] using hlen
  · intro i
    exact ⟨hout _ (by simp [tasks]) (),hout _ (by simp [tasks]) ()⟩
  intro u hu hM
  have hP : Valid u := ⟨hu, by rintro ⟨b,i⟩; cases b; exact (hM i).1; exact (hM i).2⟩
  obtain ⟨hs,hp,h⟩ := hvalid u hP
  refine ⟨hs,hp,fun i => ?_⟩
  exact ⟨by simpa [Val,reg,hu] using h (false,i) (by simp [tasks]) (),
    by simpa [Val,reg,hu] using h (true,i) (by simp [tasks]) ()⟩
