-- Prove2me | solution 1 for FiniteWitnessCover.fixed_first_verified_witness_from_distributional_coverage
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T15:41:43.875915+00:00
-- url     : https://prove2.me/submissions/bcac2c88-80f3-4c0f-879e-eaa55c326c89

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open scoped BigOperators

section
variable {X C : Type} [DecidableEq X] (test : C → X → Bool)
private def remaining (u : Finset X) (cs : List C) := u.filter (fun x => cs.any (fun c=>test c x) = false)
private lemma rem_sub (u : Finset X) (cs : List C) : remaining test u cs ⊆ u := Finset.filter_subset _ _
private lemma rem_cons (u : Finset X) (cs : List C) (c : C) :
    remaining test u (c::cs) = (remaining test u cs).filter (fun x=>!(test c x)) := by
  ext; simp [remaining,and_left_comm,and_assoc,and_comm]
private lemma rem_append (u : Finset X) (cs ds : List C) :
    remaining test u (cs++ds) = remaining test (remaining test u cs) ds := by
  ext; simp [remaining,and_assoc]
private lemma halve {D u : Finset X} {k : Nat} (hk : k>0) (hu : u⊆D)
    (get : ∀ U : Finset X, U⊆D → U.Nonempty → ∃ c : C,U.card ≤ k*(U.filter (test c ·)).card) :
    ∃ cs : List C, cs.length≤k ∧ 2*(remaining test u cs).card≤u.card := by
  have loop (t : Nat) : ∃ cs : List C, cs.length≤t ∧
      (2*(remaining test u cs).card≤u.card ∨ t*u.card + 2*k*(remaining test u cs).card ≤ 2*k*u.card) := by
    induction t with
    | zero => exact ⟨[],le_rfl,Or.inr (by simp [remaining])⟩
    | succ t ih =>
      obtain ⟨cs,ln,inv⟩ := ih
      let r := remaining test u cs
      by_cases small : 2*r.card ≤ u.card
      · exact ⟨cs,ln.trans (Nat.le_succ _),Or.inl small⟩
      · have big := inv.resolve_left small
        have rn : r.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨c,hc⟩ := get r ((rem_sub test u cs).trans hu) rn
        have partition : (r.filter (fun x=>!(test c x))).card+(r.filter (fun x=>test c x)).card = r.card := by
          simpa [Nat.add_comm] using Finset.card_filter_add_card_filter_not (s:=r) (p:=fun x=>test c x=true)
        refine ⟨c::cs,Nat.succ_le_succ ln,Or.inr ?_⟩
        rw [rem_cons]; change (t+1)*u.card+2*k*(r.filter (fun x=>!(test c x))).card≤_
        change t*u.card+2*k*r.card≤_ at big
        have eq := congrArg (fun v => 2*k*v) partition
        nlinarith only [big,eq,hc,small]
  obtain ⟨cs,ln,inv⟩ := loop k; refine ⟨cs,ln,inv.elim id (fun h=>?_ )⟩
  have mul : k*(2*(remaining test u cs).card)≤k*u.card := by nlinarith only [h]
  exact Nat.le_of_mul_le_mul_left mul hk
private lemma allCovered {D : Finset X} {k : Nat} (hk : k>0)
    (get : ∀ U : Finset X, U⊆D → U.Nonempty → ∃ c : C,U.card ≤ k*(U.filter (test c ·)).card)
    (t : Nat) (U : Finset X) (sub : U⊆D) (h : U.card<2^t) :
    ∃ cs : List C,cs.length≤k*t ∧ remaining test U cs=∅ := by
  induction t generalizing U with
  | zero => have u0 : U=∅ := Finset.card_eq_zero.mp (by simpa using h); exact ⟨[],by simp,by simp [u0,remaining]⟩
  | succ t ih =>
    obtain ⟨cs,len,half⟩ := halve test hk sub get
    rw [pow_succ] at h
    obtain ⟨ds,ln,done⟩ := ih (remaining test U cs) ((rem_sub test U cs).trans sub) (by omega)
    refine ⟨cs++ds,by rw [List.length_append,Nat.mul_succ];omega,?_⟩; simpa [rem_append] using done
end

private lemma findOK {X C W : Type} (cand : C→X→W) (valid : X→W→Bool) (x : X) (cs : List C) :
    let p := cs.find? (fun c=>valid x (cand c x))
    (p.map (fun c=>cand c x)).isSome = cs.any (fun c=>valid x (cand c x)) ∧
    ∀ w,(p.map (fun c=>cand c x))=some w → valid x w=true := by
  induction cs with
  | nil=>simp
  | cons c cs ih=>cases v : valid x (cand c x) <;> simp [List.find?_cons,List.any_cons,v] at ih ⊢ <;> assumption

theorem solution {C W : Type} (n k : Nat) (hk : k>0) (D : Finset (Fin n → Bool))
    (cand : C → (Fin n → Bool) → W) (valid : (Fin n → Bool) → W → Bool)
    (sound : ∀ x w, valid x w=true → x∈D)
    (cover : ∀ μ : (Fin n → Bool) → ℝ, (∀ x, 0≤μ x) → 0 < ∑x∈D,μ x →
      ∃ c : C, (∑x∈D,μ x) ≤ k*(∑x∈D, if valid x (cand c x) then μ x else 0)) :
    ∃ cs : List C, cs.length≤k*(n+1) ∧ ∀ x,
      let w := (cs.find? (fun c => valid x (cand c x))).map (fun c => cand c x)
      w.isSome = decide (x∈D) ∧ ∀ v, w=some v → valid x v=true := by
  let test := fun (c : C) (x : Fin n→Bool) => valid x (cand c x)
  have gets (U : Finset (Fin n→Bool)) (hu : U⊆D) (ne : U.Nonempty) : ∃ c : C,U.card ≤ k*(U.filter (test c ·)).card := by
    let μ := fun x : Fin n→Bool => if x∈U then (1:ℝ) else 0
    have dd : D.filter (fun x=>x∈U)=U := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hu)
    have total : (∑x∈D,μ x)=(U.card:ℝ) := by dsimp only [μ];rw [←Finset.sum_filter,dd];simp
    obtain ⟨c,hc⟩ := cover μ (fun x=> by dsimp [μ];split <;> norm_num) (by rw [total];exact_mod_cast Finset.card_pos.mpr ne)
    have hits : (∑x∈D, if valid x (cand c x) then μ x else 0) = ((U.filter (test c ·)).card:ℝ) := by
      calc _ = ∑x∈D, if x∈U then (if test c x then (1:ℝ) else 0) else 0 := by
             apply Finset.sum_congr rfl; intro x _; by_cases h : x∈U <;> cases b : valid x (cand c x) <;> simp [μ,h,test,b]
           _ = _ := by rw [←Finset.sum_filter,dd,←Finset.sum_filter];simp
    rw [hits,total] at hc; exact ⟨c,by exact_mod_cast hc⟩
  have size : D.card≤2^n := by simpa using D.card_le_univ
  have bigger : (2:Nat)^n<2^(n+1) := by rw [pow_succ];have := Nat.two_pow_pos n;omega
  obtain ⟨cs,len,empty⟩ := allCovered test hk gets (n+1) D (by rfl) (size.trans_lt bigger)
  refine ⟨cs,len,fun x=>?_⟩; obtain ⟨someOK,wOK⟩ := findOK cand valid x cs; refine ⟨someOK.trans ?_,wOK⟩
  by_cases hx : x∈D
  · simp only [hx,decide_true]; by_contra! none
    have h : x∈remaining test D cs := Finset.mem_filter.mpr ⟨hx,Bool.eq_false_iff.mpr none⟩
    simp [empty] at h
  · simp only [hx,decide_false]; apply Bool.eq_false_iff.mpr;intro yes
    obtain ⟨c,_,ok⟩ := List.any_eq_true.mp yes;exact hx (sound x _ ok)
