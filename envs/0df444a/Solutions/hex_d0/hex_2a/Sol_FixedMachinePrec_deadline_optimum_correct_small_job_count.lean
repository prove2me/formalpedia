-- Prove2me | solution 1 for FixedMachinePrec.deadline_optimum_correct_small_job_count
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T13:00:55.769723+00:00
-- url     : https://prove2.me/submissions/e932fad4-84a8-44e7-b975-d38fbbce831f

import Mathlib
import Definitions.hex_21.hex_5f.Def_FixedMachinePrec_Deadline
import Theorems.hex_c4.hex_a1.Thm_FixedMachinePrec_lemma_5_1
import Theorems.hex_de.hex_b0.Thm_FixedMachinePrec_lemma_5_2
import Theorems.hex_01.hex_76.Thm_FixedMachinePrec_generateFamily_extensional
import Theorems.hex_60.hex_9b.Thm_FixedMachinePrec_serialSchedule_meets_job_count
import Theorems.hex_a7.hex_de.Thm_FixedMachinePrec_extract_padded_deadline
import Theorems.hex_a0.hex_07.Thm_FixedMachinePrec_fill_slot_schedule_with_dummies
import Theorems.hex_8a.hex_c6.Thm_FixedMachinePrec_theorem_5_6
import Theorems.hex_68.hex_b6.Thm_FixedMachinePrec_all_slots_short_hierarchy
import Theorems.hex_75.hex_09.Thm_FixedMachinePrec_theorem_5_9

open FixedMachinePrec


private theorem slot_capacity {G : Instance} {m T : ℕ} {τ : Fin G.n → ℕ}
    (h : IsSlotSchedule G m T τ) : G.n ≤ T * m := by
  have hmap : ((Finset.univ : Finset (Fin G.n)) : Set (Fin G.n)).MapsTo τ (Finset.Icc 1 T) :=
    fun x _ => Finset.mem_Icc.mpr (h.1 x)
  have e := Finset.card_eq_sum_card_fiberwise hmap
  calc
    G.n = ∑ t ∈ Finset.Icc 1 T, (Finset.univ.filter fun x => τ x = t).card := by simpa using e
    _ ≤ ∑ _t ∈ Finset.Icc 1 T, m := Finset.sum_le_sum fun t _ => h.2.1 t
    _ = T * m := by simp [Nat.card_Icc]

private theorem full_count {N m} {p : Fin N → Fin N → Prop} {W S} (hs : IsFullSchedule p m W S) : W.card = m*S.length := by
  obtain ⟨hslot,hdis,hu,horder⟩ := hs
  clear horder
  rw [← hu]; clear hu
  induction S with
  | nil => simp
  | cons a s ih =>
    have hd := List.pairwise_cons.mp hdis
    have dj : Disjoint a (s.foldr (· ∪ ·) ∅) := by
      have aux (l : List (Finset (Fin N))) (h : ∀ b ∈ l, Disjoint a b) : Disjoint a (l.foldr (· ∪ ·) ∅) := by
        induction l with
        | nil => simp
        | cons b l ih => simp [h b (by simp),ih (fun c hc => h c (by simp [hc]))]
      exact aux _ hd.1
    simp only [List.foldr_cons,Finset.card_union_of_disjoint dj,List.length_cons,Nat.mul_add,Nat.mul_one]
    rw [(hslot a (by simp)).1,ih (fun b hb => hslot b (by simp [hb])) hd.2,Nat.add_comm]

private theorem search_bracket (G : Instance) (m : ℕ)
    (hd : ∀ T, (deadline G m T = none ↔ ¬DeadlineFeasible G m T) ∧ ∀ σ, deadline G m T = some σ → σ.MeetsDeadline m T)
    (fuel l u : ℕ) (σ : SlotSchedule G) (hw : u-l ≤ fuel) (hno : ¬DeadlineFeasible G m l) (hyes : σ.MeetsDeadline m u) :
    let res := optimumLoop G m fuel l u σ
    (∀ t < res.1, ¬DeadlineFeasible G m t) ∧ res.2.MeetsDeadline m res.1 := by
  have finish (l u : ℕ) (σ : SlotSchedule G) (h : u-l ≤ 1) (hl : ¬DeadlineFeasible G m l) (hu : σ.MeetsDeadline m u) :
      (∀ t < u, ¬DeadlineFeasible G m t) ∧ σ.MeetsDeadline m u := by
    refine ⟨?_,hu⟩
    rintro t ht ⟨ρ,hf,hc⟩
    exact hl ⟨ρ,hf,hc.trans (by exact_mod_cast (show t ≤ l by omega))⟩
  induction fuel generalizing l u σ with
  | zero => exact finish l u σ (by omega) hno hyes
  | succ fuel ih =>
    simp only [optimumLoop]
    split
    · split
      · rename_i he; exact ih _ _ _ (by omega) ((hd _).1.mp he) hyes
      · rename_i s he; exact ih _ _ _ (by omega) hno ((hd _).2 s he)
    · exact finish l u σ (by omega) hno hyes

theorem solution (m : ℕ) (hm : 3 ≤ m) (G : Instance) (hG : G.Acyclic) (hnShort : G.n ≤ 2*m+8) :
    (∀ T : ℕ, (deadline G m T = none ↔ ¬ DeadlineFeasible G m T) ∧
      ∀ σ, deadline G m T = some σ → σ.MeetsDeadline m T) ∧
    (∃ ρ : Schedule G m, (optimum G m).2.Realizes ρ ∧ IsOptimum ρ ∧
      ρ.cmax = ((optimum G m).1 : ℝ)) := by
  classical
  have hm1 : 1 ≤ m := by omega
  by_cases zero : G.n = 0
  · let ρ : Schedule G m := ⟨fun _ => 0,fun _ => ⟨0,hm1⟩⟩
    have no (x : Fin G.n) : False := by have := x.isLt; omega
    have real : (emptySchedule G).Realizes ρ := fun x => (no x).elim
    have feas : ρ.Feasible := ⟨fun x => (no x).elim,fun x => (no x).elim,fun x => (no x).elim⟩
    have cm (s : Schedule G m) : s.cmax = 0 := by simp [Schedule.cmax,zero]
    constructor
    · intro T
      have hd : DeadlineFeasible G m T := ⟨ρ,feas,by simp [cm]⟩
      simp only [deadline,zero,if_true,reduceCtorEq,hd,not_true_eq_false,iff_self,true_and,Option.some.injEq]
      rintro σ rfl; exact ⟨ρ,real,feas,by simp [cm]⟩
    · exact ⟨ρ,by simpa [optimum,zero] using real,⟨feas,fun s _ => by simp [cm]⟩,by simp [cm,optimum,zero]⟩
  have hn : 0 < G.n := by omega
  obtain ⟨low,_,pad⟩ := lemma_5_2 m hm1 G hG hn
  have serial := serialSchedule_meets_job_count m hm1 G hG
  have correct (T : ℕ) : (deadline G m T = none ↔ ¬ DeadlineFeasible G m T) ∧ ∀ σ, deadline G m T = some σ → σ.MeetsDeadline m T := by
    by_cases lo : T < ceilDiv G.n m
    · simp [deadline,zero,lo,low _ lo]
    by_cases big : G.n ≤ T
    · obtain ⟨ρ,hr,hf,hc⟩ := serial
      have ht := hc.trans (show (G.n : ℝ) ≤ T by exact_mod_cast big)
      have hd : DeadlineFeasible G m T := ⟨ρ,hf,ht⟩
      simp only [deadline,zero,lo,big,if_false,if_true,reduceCtorEq,hd,not_true_eq_false,iff_self,true_and,Option.some.injEq]
      rintro σ rfl; exact ⟨ρ,hr,hf,ht⟩
    let p := paddedPrec G (m*T)
    have po : IsStrictOrder' p := ⟨fun x ⟨hx,hy,h⟩ => hG _ h,fun x y z ⟨hx,hy,h⟩ ⟨_,hz,h'⟩ => ⟨hx,hz,h.trans h'⟩⟩
    let r := topoRank p
    let F := family p r m (4*m+5)
    let C := family p r m (m+3)
    have atom (a : Atom (m*T)) (h : a.Valid m) : a.eval p r ∈ F := by
      simp only [F,family,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨.atom a,h,show 1 ≤ 4*m+5 by omega,rfl⟩
    have h0 := atom .empty trivial; have hJ := atom .univ trivial
    have hdl : deadline G m T = (evaluateFamily p m F C Finset.univ).map (extractSchedule G) := by
      unfold deadline
      simp only [zero,lo,big,if_false]
      simp only [generateFamily_extensional m _ _ (4*m+5) (by omega),generateFamily_extensional m _ _ (m+3) (by omega)]
      cases ev : evaluateFamily p m F C Finset.univ <;> rfl
    have size : G.n ≤ m*T := by
      have q : (G.n+m-1)/m < T+1 := Nat.lt_succ_of_le (Nat.le_of_not_gt lo)
      have h := (Nat.div_lt_iff_lt_mul hm1).mp q
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm T m] at h; omega
    cases ev : evaluateFamily p m F C Finset.univ with
    | none =>
      have neg : ¬DeadlineFeasible G m T := by
        intro hf
        obtain ⟨s,hs,hlen⟩ := ((pad T (by omega) (by omega)).1).mp hf
        have desc := all_slots_short_hierarchy m p r s hs (by omega)
        have yes := (theorem_5_9 m hm1 p po F C h0 hJ).2 desc
        simp [ev] at yes
      simp [hdl,ev,neg]
    | some s =>
      have hs := theorem_5_6 m hm1 p po F C h0 hJ _ _ ev
      have len : s.length = T := by have h := full_count hs; simp only [Finset.card_univ,Fintype.card_fin] at h; nlinarith
      have meet := extract_padded_deadline G m T size s hs len
      have ⟨ρ,_,hf,hc⟩ := meet
      have hd : DeadlineFeasible G m T := ⟨ρ,hf,hc⟩
      simp only [hdl,ev,Option.map_some,reduceCtorEq,hd,not_true_eq_false,iff_self,true_and,Option.some.injEq]
      rintro σ rfl; exact meet
  refine ⟨correct,?_⟩
  have ceilpos : 0 < ceilDiv G.n m := by
    apply (Nat.le_div_iff_mul_le hm1).mpr; simp; omega
  have bound := search_bracket G m correct (G.n+1) (ceilDiv G.n m-1) G.n (serialSchedule G) (by omega) (low _ (by omega)) serial
  rw [optimum,if_neg zero]
  let res := optimumLoop G m (G.n+1) (ceilDiv G.n m-1) G.n (serialSchedule G)
  obtain ⟨hmin,ρ,hr,hf,hc⟩ := bound
  have lower (s : Schedule G m) (hs : s.Feasible) : (res.1 : ℝ) ≤ s.cmax := by
    obtain ⟨u,τ,hτ,hu⟩ := lemma_5_1 m hm1 G hG s hs
    obtain ⟨L,hL,hlen⟩ := fill_slot_schedule_with_dummies G m u τ hτ
    have sz : G.n ≤ m*u := by simpa [Nat.mul_comm] using slot_capacity hτ
    obtain ⟨s',_,hs',hc'⟩ := extract_padded_deadline G m u sz L hL hlen
    have hu' : res.1 ≤ u := by by_contra! h; exact hmin u h ⟨s',hs',hc'⟩
    exact (show (res.1 : ℝ) ≤ u by exact_mod_cast hu').trans hu
  exact ⟨ρ,hr,⟨hf,fun s hs => hc.trans (lower s hs)⟩,le_antisymm hc (lower ρ hf)⟩
