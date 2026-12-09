-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_half_phase_progress
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:37:12.053882+00:00
-- url     : https://prove2.me/submissions/7f96c8cf-98cd-4eb2-a3ee-87217c1ae7d5

import Definitions.hex_8a.hex_34.Def_DynApproxIdx_Main_PhaseSlicing
open DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynBrooks DynApproxIdx.Main.NativeFIFO.PhaseSlicing
private theorem enough (cap : ℕ) (flush : Flushes cap) : 0<cap := by
  by_contra! h
  obtain rfl : cap = 0 := by omega
  have wrong := flush 1 (by decide) [] (by trivial) 0 (by decide)
  change ([],[Op.ins 0 0,Op.ins 1 0,Op.del 0,Op.del 0]) =
    ([Op.ins 0 0,Op.ins 1 0,Op.del 0,Op.del 0],[]) at wrong
  cases wrong

private theorem tick (first q N r cap : ℕ) (capPos : 0<cap) :
    let n:=remaining first q N r
    let flag:=ready first q N r
    let svc:=if first≤r+1 then cap else 0
    let take:=if flag then 0 else if svc=0 then min n q else n
    let done:=flag || decide (n<q ∨ svc≠0)
    take+remaining first q N (r+1)=n ∧ done=ready first q N (r+1) ∧
    (flag=true → n=0) ∧ (flag=false →
      (take≤q ∨ 0<svc) ∧
      (if done then ¬(q≤take ∧ svc=0) ∧ take=n else take=q ∧ svc=0)) ∧
    (N≤first*q → take≤q) := by
  dsimp only
  by_cases was : first≤r
  · have now : first≤r+1:=by omega
    simp [remaining,ready,was,now]
  · by_cases now : first≤r+1
    · have eq : first=r+1:=by omega
      simp only [remaining,ready,was,now,if_true,if_false,false_or,true_or,decide_true,
        ne_of_gt capPos,add_zero]
      by_cases past:N<r*q
      · simp [past,show N-r*q=0 by omega]
      · simp [past,ne_of_gt capPos,capPos]; rw [eq,Nat.add_mul]; omega
    · simp only [remaining,ready,was,now,if_true,if_false,false_or,ne_eq,not_true_eq_false,
        or_false,Nat.add_mul,Nat.one_mul]
      by_cases past:N<r*q
      · have next:N<r*q+q:=by omega
        simp [past,next,show N-r*q=0 by omega];omega
      · by_cases within:N-r*q<q
        · have next:N<r*q+q:=by omega
          simp [past,within,next,Nat.min_eq_left within.le]; omega
        · have next:¬N<r*q+q:=by omega
          simp [past,within,next,Nat.min_eq_right (by omega : q≤N-r*q)]; omega

private theorem sourceDeadline (K : ℝ) (s N : ℕ) (bound : (N:ℝ)≤K*s) :
    N≤((phaseLength s+1)/2)*initialSteps K := by
  have n : (N:ℝ)≤(⌈K⌉₊:ℕ)*(s:ℝ) := bound.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have p : N≤⌈K⌉₊*s := by exact_mod_cast n
  have size : s≤16*((phaseLength s+1)/2) := by unfold phaseLength;omega
  unfold initialSteps
  calc N≤⌈K⌉₊*(16*((phaseLength s+1)/2)) := p.trans (Nat.mul_le_mul_left _ size)
       _≤((phaseLength s+1)/2)*(32*(⌈K⌉₊+1)) := by nlinarith

private theorem sourceFixed {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w)
    (fixed : step R η s=s) (n : ℕ) : run R η s n=s := by
  induction n with
  | zero=>rfl
  | succ n ih=>change (step R η)^[n+1] s=s;rw [Function.iterate_succ_apply'];change step R η (run R η s n)=s;rw [ih,fixed]

private theorem failed {w : ℕ} (R : Program) (v : Config w) (nr : ¬jobRunning R v) (nb : ¬IsCompleted R v) :
    R[v.pc]?=none ∨ R[v.pc]?=some .halt := by
  cases h:R[v.pc]? with
  | none=>exact Or.inl rfl
  | some op=>
    cases op with
    | halt=>exact Or.inr rfl
    | read i=>
      have empty:v.input=[]:=by simpa [jobRunning,h] using nr
      exact (nb ⟨⟨i,h⟩,empty⟩).elim
    | _=>simp [jobRunning,h] at nr

private theorem sourceBefore {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w) (n : ℕ)
    (finish : IsCompleted R (run R η s n)) (early : ∀ i < n,¬IsCompleted R (run R η s i)) :
    ∀ i < n,jobRunning R (run R η s i) := by
  intro i hi
  by_contra fail
  obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le hi.le
  have st:=failed R _ fail (early i hi)
  have fixed:step R η (run R η s i)=run R η s i := by
    rcases st with outside|halt
    · simp [step,outside]
    · simp [step,halt]
  have same:run R η s n=run R η s i := by
    rw [hr];change (step R η)^[i+r] s=_
    rw [Nat.add_comm i r,Function.iterate_add_apply]
    exact sourceFixed R η _ fixed r
  exact early i hi (same▸finish)


private theorem firstTime {w} (R : Program) (η : ℕ→BitVec w) (s : Config w)
    (bound : ℝ) (finite : LeReal (time R η s) bound) :
    ∃ N : ℕ,(N:ℝ)≤bound ∧ IsCompleted R (run R η s N) ∧ ∀i<N,jobRunning R (run R η s i) := by
  classical
  obtain ⟨m,hm,mb⟩:=finite
  by_cases hit : ∃n,IsCompleted R (run R η s n)
  · let N:=Nat.find hit
    have low : (N:ℕ∞)≤time R η s := by
      unfold time; refine le_iInf fun n=>le_iInf fun h=>?_ 
      exact_mod_cast Nat.find_min' hit h
    rw [hm] at low
    have small : N ≤ m := by exact_mod_cast low
    have closed:=Nat.find_spec hit
    exact ⟨N,(by exact_mod_cast small : (N:ℝ) ≤ m) |>.trans mb,closed,sourceBefore R η s N closed (fun i hi=>Nat.find_min hit hi)⟩
  · have dead:∀i,¬IsCompleted R (run R η s i):=fun i h=>hit ⟨i,h⟩
    simp [time,dead] at hm

private theorem prefixShift {w} (R : Program) (η : ℕ→BitVec w) (s : Config w) (a b : ℕ) :
    run R η (run R η s a) b=run R η s (a+b) := by
  unfold run;rw [Nat.add_comm a b,Function.iterate_add_apply]

theorem solution (cap : ℕ) (flush : Flushes cap) (ctl : ReplayController) (scale : 2≤ctl.baseSize) :
    let first:=(phaseLength ctl.baseSize+1)/2;let svc:=ctl.quota cap
    (0<first ∧ 0<cap ∧ (0<svc ↔ first≤ctl.age+1)) ∧
    (∀ q N,let n:=PhaseSlicing.remaining first q N ctl.age;let flag:=PhaseSlicing.ready first q N ctl.age
      let executed:=if flag then 0 else if svc=0 then min n q else n
      let done:=flag || decide (n<q ∨ svc≠0)
      executed+PhaseSlicing.remaining first q N (ctl.age+1)=n ∧ done=PhaseSlicing.ready first q N (ctl.age+1) ∧
      (flag=true → n=0) ∧ (flag=false → (executed≤q ∨ 0<svc) ∧ (if done then ¬(q≤executed ∧ svc=0) ∧ executed=n else executed=q ∧ svc=0)) ∧
      (N≤first*q → executed≤q)) ∧
    (∀ (R : Program) (K : ℝ) (k w : ℕ) (η : ℕ→BitVec w) (τ : List Op) (V : ℝ),
      SourceJobTimes R η k ctl.baseSize τ (K*ctl.baseSize) V →
      let q:=initialSteps K;let s:=initConfig w [k,ctl.baseSize]
      ∃ N,N≤first*q ∧ IsCompleted R (run R η s N) ∧ ∀ r,
        let n:=PhaseSlicing.remaining first q N r;let p:=run R η s (N-n)
        IsCompleted R (run R η p n) ∧ (∀i<n,jobRunning R (run R η p i)) ∧
          (first≤r → n=0 ∧ PhaseSlicing.ready first q N r=true)) := by
  intro first svc
  have cp:=enough cap flush
  have fp:0<first:=by dsimp [first,phaseLength];omega
  refine ⟨⟨fp,cp,?_⟩,(fun q N=>tick first q N ctl.age cap cp),?_⟩
  · change 0<(if first≤ctl.age+1 then cap else 0) ↔ _
    split <;> simp_all
  · intro R K k w η τ V bounds q s
    have timed : LeReal (time R η s) (K*ctl.baseSize) := bounds.1
    obtain ⟨N,hn,closed,live⟩:=firstTime R η s _ timed
    refine ⟨N,sourceDeadline K _ N hn,closed,?_⟩
    intro r n p
    have le:n≤N:=by dsimp [n,PhaseSlicing.remaining];split <;> omega
    refine ⟨?_,?_,?_⟩
    · change IsCompleted R (run R η (run R η s (N-n)) n)
      rwa [prefixShift,Nat.sub_add_cancel le]
    · intro i hi;change jobRunning R (run R η (run R η s (N-n)) i)
      rw [prefixShift];exact live _ (by omega)
    · intro serviced;simp [n,PhaseSlicing.remaining,PhaseSlicing.ready,serviced]
