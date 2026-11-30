-- Prove2me | solution 1 for CyclicBinaryMarginals.closed_marginals_iff_two_layer_flows
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:32:35.345134+00:00
-- url     : https://prove2.me/submissions/21614bc8-04b4-4603-9cc6-baa67b239f5c

import Definitions.hex_10.hex_04.Def_B66P0703
open CyclicBinaryMarginals

private theorem baseEnd (w : Path 0 → ℝ) : endMass w=w := by
  funext a; change (∑ p : Bool, if p=a then w p else 0)=w a; cases a <;> simp

private theorem rowIdentity {n : Nat} (w : Path (n+1) → ℝ) : row (edgeMass w) = endMass (prefixMass w) := by
  funext a; simp only [row,edgeMass,endMass,prefixMass,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp

private theorem colIdentity {n : Nat} (w : Path (n+1) → ℝ) : col (edgeMass w) = endMass w := by
  funext b; unfold col edgeMass endMass
  change _ = ∑ p : Path n × Bool, if p.2=b then w p else 0
  rw [Fintype.sum_prod_type,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _
  cases b <;> cases h : last p <;> simp [h]

private theorem prjNonneg {n : Nat} (w : Path (n+1) → ℝ) (hw : ∀ p,0 ≤ w p) (p : Path n) : 0 ≤ prefixMass w p := add_nonneg (hw _) (hw _)

private theorem forward (n : Nat) (w : Path n → ℝ) (hw : ∀ p,0≤w p) :
    (edges n w).length=n ∧ Flow (initialMass n w) (edges n w) (endMass w) := by
  induction n with
  | zero => exact ⟨rfl,by rw [baseEnd]; exact .nil⟩
  | succ n ih =>
    obtain ⟨len,fl⟩ := ih (prefixMass w) (prjNonneg w hw)
    refine ⟨by simp [edges,len],?_⟩
    rw [←colIdentity]; apply Flow.step; · simpa only [rowIdentity,initialMass] using fl
    intro a b; apply Finset.sum_nonneg; intro p _; split_ifs; exact hw _; exact le_rfl

private theorem extend {n : Nat} (w : Path n → ℝ) (hw : ∀ p,0≤w p) (T : Table)
    (ht : ∀ a b, 0≤T a b) (matchR : endMass w=row T) :
    ∃ z : Path (n+1) → ℝ, (∀ p,0 ≤ z p) ∧ prefixMass z=w ∧ edgeMass z=T := by
  classical
  let z : Path (n+1) → ℝ := fun p => w p.1 * (T (last p.1) p.2 / row T (last p.1))
  have hr (a : Bool) : 0≤row T a := add_nonneg (ht _ _) (ht _ _)
  have mass (p : Path n) : w p ≤ row T (last p) := by
    rw [←matchR]; unfold endMass
    have h := Finset.single_le_sum (f:=fun u : Path n => if last u=last p then w u else 0) (fun i _ => by split_ifs <;> simp [hw]) (Finset.mem_univ p)
    simpa using h
  refine ⟨z,fun p => mul_nonneg (hw _) (div_nonneg (ht _ _) (hr _)),?_,?_⟩
  · funext p; change w p*(T (last p) false / _) + w p*(T (last p) true / _) = w p
    by_cases h : row T (last p)=0
    · have hh : w p=0 := le_antisymm ((mass p).trans_eq h) (hw _); simp [hh]
    · rw [←mul_add,←add_div]; change w p*(row T (last p)/row T (last p))=w p; simp [h]
  · funext a b
    have eq : edgeMass z a b = endMass w a * (T a b / row T a) := by
      rw [edgeMass,endMass,Finset.sum_mul]; apply Finset.sum_congr rfl; intro p _
      by_cases h : last p=a <;> simp [z,h]
    rw [eq,matchR]; by_cases h : row T a = 0
    · have ht0 : T a b=0 := by
        unfold row at h; cases b <;> linarith [ht a false,ht a true]
      simp [ht0]
    · field_simp

private theorem backward {s t : Mass} {T : List Table} (hs : ∀ a,0≤s a) (flow : Flow s T t) :
    ∃ w : Path T.length → ℝ, (∀ p,0≤w p) ∧ initialMass T.length w=s ∧ endMass w=t ∧ edges T.length w=T := by
  induction flow with
  | nil => exact ⟨s,hs,rfl,baseEnd s,rfl⟩
  | @step ts A _ ht ih =>
    obtain ⟨w,hw,first,last',ew⟩ := ih
    obtain ⟨z,hz,pr,edge⟩ := extend w hw A ht last'
    refine ⟨z,hz,?_,?_,?_⟩
    · change initialMass ts.length (prefixMass z) = s; rw [pr,first]
    · rw [←colIdentity,edge]
    · change edgeMass z :: edges ts.length (prefixMass z) = A::ts; rw [edge,pr,ew]

theorem solution (n : Nat) (T : List CyclicBinaryMarginals.Table) :
    CyclicBinaryMarginals.closedWitness n T ↔ CyclicBinaryMarginals.closedFlows n T := by
  constructor
  · rintro ⟨v,w,hv,total,hw,ends,eq⟩
    refine ⟨v,fun a => edges n (w a),hv,total,?_,eq⟩; intro a
    obtain ⟨len,flow⟩ := forward n (w a) (hw a)
    exact ⟨len,by simpa only [(ends a).1,(ends a).2] using flow⟩
  · rintro ⟨v,F,hv,total,flows,eq⟩
    have liftOne (a : Bool) : ∃ w : Path n → ℝ, (∀ p,0≤w p) ∧ initialMass n w=atom a (v a) ∧ endMass w=atom a (v a) ∧ edges n w=F a := by
      rw [←(flows a).1]; exact backward (fun b => by unfold atom; split_ifs <;> simp [hv]) (flows a).2
    choose w hw hs ht he using liftOne
    exact ⟨v,w,hv,total,hw,fun a => ⟨hs a,ht a⟩,by simpa only [he] using eq⟩
