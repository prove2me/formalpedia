-- Prove2me | solution 1 for KeychainProblem.matching_auction_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:54:38.870418+00:00
-- url     : https://prove2.me/submissions/efb6af67-d8ae-47e5-aea7-4c72c4ad37ac

import Definitions.hex_42.hex_a3.Def_KeychainProblem_MatchingAuction
import Theorems.hex_f7.hex_bd.Thm_KeychainProblem_fact_1

open KeychainProblem KeychainProblem.MatchingAuction
namespace KCAuction

theorem choice_iff {J : MWLMInst} {S A : Finset (Fin J.b)} :
    A ∈ choices J S ↔ IsAntichainIn J.T S A := by simp [choices,IsAntichainIn]

theorem val_bound (J : MWLMInst) (i : Fin J.a) {S A : Finset (Fin J.b)}
    (h : IsAntichainIn J.T S A) : ∑ j ∈ A, gain J i j ≤ valuation J i S :=
  Finset.le_sup' (fun B => ∑ j ∈ B, gain J i j) (choice_iff.mpr h)

theorem attains (J : MWLMInst) (i : Fin J.a) (S : Finset (Fin J.b)) :
    ∃ A : Finset (Fin J.b), IsAntichainIn J.T S A ∧ ∑ j ∈ A, gain J i j = valuation J i S := by
  obtain ⟨A,hA,hm⟩ := Finset.exists_max_image (choices J S) (fun A => ∑ j ∈ A, gain J i j)
    ⟨∅,choice_iff.mpr ⟨Finset.empty_subset _,by simp⟩⟩
  have ha := choice_iff.mp hA
  exact ⟨A,ha,le_antisymm (val_bound J i ha) (Finset.sup'_le _ _ hm)⟩

theorem valid (J : MWLMInst) (hv : J.Valid) (B : ℕ) : (auction J B).Valid := by
  intro (i : Fin J.a)
  suffices hf : IsAntichainFn (m := J.b) (fun S => (valuation J i S : ℝ)) by
    obtain ⟨hx,hm,hn⟩ := KeychainProblem.fact_1 _ _ hf
    exact ⟨hn,hm,hx⟩
  refine ⟨J.c,J.T,fun j => (gain J i j : ℝ),?_,hv,?_⟩
  · intro j
    change (0:ℝ) ≤ (gain J i j : ℝ)
    exact_mod_cast (show (0:ℚ) ≤ gain J i j by unfold gain; split <;> simp)
  · intro (S : Finset (Fin J.b))
    obtain ⟨A,hA,hm⟩ := attains J i S
    change (valuation J i S : ℝ) = sSup _
    symm
    apply IsGreatest.csSup_eq
    constructor
    · refine ⟨fun _ => A,fun _ => hA,?_⟩
      have e : Finset.univ.biUnion (fun _ : Fin 1 => A) = A := by ext; simp
      rw [e,← hm,Rat.cast_sum]
    · rintro r ⟨F,hF,rfl⟩
      have he : Finset.univ.biUnion F = F 0 := by ext; simp
      rw [he]
      change ∑ j ∈ F 0, (gain J i j : ℝ) ≤ (valuation J i S : ℝ)
      exact_mod_cast val_bound J i (hF 0)

def row {J : MWLMInst} (M : Finset (Fin J.a × Fin J.b)) (i : Fin J.a) : Finset (Fin J.b) :=
  Finset.univ.filter fun j => (i,j) ∈ M

theorem weight (J : MWLMInst) (M : Finset (Fin J.a × Fin J.b)) :
    J.weight M = ∑ i, ∑ j ∈ row (J := J) M i, (J.w i j : ℝ) := by
  unfold MWLMInst.weight row
  simp only [Finset.sum_filter]
  let f := fun e : Fin J.a × Fin J.b => if e ∈ M then (J.w e.1 e.2 : ℝ) else 0
  change _ = ∑ i, ∑ j, f (i,j)
  rw [← Finset.sum_product,Finset.univ_product_univ]
  unfold f
  rw [← Finset.sum_filter]
  simp

private theorem right_uni {J : MWLMInst} {M : Finset (Fin J.a × Fin J.b)} (h : J.IsLaminarMatching M)
    {i i' : Fin J.a} {j : Fin J.b} (hi : (i,j) ∈ M) (hi' : (i',j) ∈ M) : i = i' :=
  congrArg Prod.fst (Finset.card_le_one.mp (h.2.1 j) _ (Finset.mem_filter.mpr ⟨hi,rfl⟩) _
    (Finset.mem_filter.mpr ⟨hi',rfl⟩))

theorem row_ac {J : MWLMInst} {M : Finset (Fin J.a × Fin J.b)} (h : J.IsLaminarMatching M)
    (i : Fin J.a) : IsAntichainIn J.T (row (J := J) M i) (row (J := J) M i) := by
  refine ⟨le_rfl,?_⟩
  intro j hj l hl hne
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨htj,htl⟩ := Finset.mem_inter.mp ht
  exact hne (congrArg Prod.snd (Finset.card_le_one.mp (h.2.2 i t) _
    (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2,rfl,htj⟩) _
    (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).2,rfl,htl⟩)))

theorem to_alloc (J : MWLMInst) (B : ℕ) (M : Finset (Fin J.a × Fin J.b)) (hM : J.IsLaminarMatching M) :
    ∃ a : Fin J.b → Option (Fin J.a), J.weight M ≤ (auction J B).welfare a := by
  let a := fun j : Fin J.b => if h : ∃ i, (i,j) ∈ M then some h.choose else none
  have ha (i : Fin J.a) : (auction J B).bundle a i = row (J := J) M i := by
    change (Finset.univ.filter (fun j : Fin J.b => a j = some i)) = Finset.univ.filter (fun j => (i,j) ∈ M)
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    dsimp only [a]
    split
    · rename_i h
      constructor
      · intro e; exact Option.some.inj e ▸ h.choose_spec
      · intro hj; exact congrArg some (right_uni hM h.choose_spec hj)
    · rename_i h
      simp [show (i,j) ∉ M from fun e => h ⟨i,e⟩]
  refine ⟨a,?_⟩
  rw [weight]
  change _ ≤ ∑ i : Fin J.a, (valuation J i ((auction J B).bundle a i) : ℝ)
  apply Finset.sum_le_sum
  intro i _
  rw [ha]
  change _ ≤ (valuation J i (row (J := J) M i) : ℝ)
  calc
    _ ≤ ∑ j ∈ row (J := J) M i, (gain J i j : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have he : J.E i j = true := hM.1 (i,j) (Finset.mem_filter.mp hj).2
      exact_mod_cast (show J.w i j ≤ gain J i j by simp [gain,he])
    _ ≤ _ := by exact_mod_cast val_bound J i (row_ac hM i)

end KCAuction


open KeychainProblem KeychainProblem.MatchingAuction
namespace KCAuction

theorem from_alloc (J : MWLMInst) (B : ℕ) (a : Fin J.b → Option (Fin J.a)) :
    ∃ M, J.IsLaminarMatching M ∧ (auction J B).welfare a = J.weight M := by
  let S : Fin J.a → Finset (Fin J.b) := fun (i : Fin J.a) => (auction J B).bundle a i
  choose A hA hm using fun i : Fin J.a => attains J i (S i)
  let M := Finset.univ.filter fun e : Fin J.a × Fin J.b => e.2 ∈ A e.1 ∧ J.E e.1 e.2 = true ∧ 0 ≤ J.w e.1 e.2
  have spec (i : Fin J.a) (j : Fin J.b) : (i,j) ∈ M ↔ j ∈ A i ∧ J.E i j ∧ 0 ≤ J.w i j := by simp [M]
  have assigned (i : Fin J.a) (j : Fin J.b) (h : j ∈ A i) : a j = some i :=
    by
      have hx := (hA i).1 h
      change j ∈ Finset.univ.filter (fun x : Fin J.b => a x = some i) at hx
      exact (Finset.mem_filter.mp hx).2
  refine ⟨M,⟨fun e h => (Finset.mem_filter.mp h).2.2.1,?_,?_⟩,?_⟩
  · intro j
    apply Finset.card_le_one.mpr
    rintro ⟨i,u⟩ hu ⟨i',v⟩ hv
    have hu' : (i,u) ∈ M ∧ u = j := Finset.mem_filter.mp hu
    have hv' : (i',v) ∈ M ∧ v = j := Finset.mem_filter.mp hv
    obtain ⟨xu,rfl⟩ := hu'
    obtain ⟨xv,rfl⟩ := hv'
    exact Prod.ext (Option.some.inj ((assigned _ _ ((spec ..).1 xu).1).symm.trans
      (assigned _ _ ((spec ..).1 xv).1))) rfl
  · intro i t
    apply Finset.card_le_one.mpr
    rintro ⟨i',u⟩ hu ⟨i'',v⟩ hv
    have hu' : (i',u) ∈ M ∧ i' = i ∧ t ∈ J.T u := Finset.mem_filter.mp hu
    have hv' : (i'',v) ∈ M ∧ i'' = i ∧ t ∈ J.T v := Finset.mem_filter.mp hv
    obtain ⟨xu,rfl,htu⟩ := hu'
    obtain ⟨xv,rfl,htv⟩ := hv'
    refine Prod.ext rfl ?_
    change u = v
    by_contra h
    have eq := (hA _).2 u ((spec ..).1 xu).1 v ((spec ..).1 xv).1 h
    have hit := Finset.mem_inter.mpr ⟨htu,htv⟩
    exact Finset.notMem_empty t (eq ▸ hit)
  · rw [weight]
    change ∑ i : Fin J.a, (valuation J i (S i) : ℝ) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [← hm,Rat.cast_sum]
    have hrow : row (J := J) M i = (A i).filter (fun j => J.E i j = true ∧ 0 ≤ J.w i j) := by
      ext j
      simp only [row,Finset.mem_filter,Finset.mem_univ,true_and,spec]
    rw [hrow,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : J.E i j = true <;> by_cases hw : 0 ≤ J.w i j <;>
      simp [gain,he,hw,max_eq_left,max_eq_right,le_of_lt] <;> linarith

theorem optimum (J : MWLMInst) (B : ℕ) : (auction J B).opt = J.opt := by
  classical
  let I := auction J B
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ I.welfare
    (show (Finset.univ : Finset (Fin J.b → Option (Fin J.a))).Nonempty from ⟨fun _ => none,by simp⟩)
  have best : IsGreatest {r : ℝ | ∃ a, I.welfare a = r} (I.welfare a) := by
    exact ⟨⟨a,rfl⟩,fun r ⟨a',e⟩ => e ▸ ha _ (Finset.mem_univ a')⟩
  obtain ⟨M,hM,he⟩ := from_alloc J B a
  have matchBest : IsGreatest {r : ℝ | ∃ M, J.IsLaminarMatching M ∧ J.weight M = r} (I.welfare a) := by
    refine ⟨⟨M,hM,he.symm⟩,?_⟩
    rintro _ ⟨M',hm',rfl⟩
    obtain ⟨a',hout⟩ := to_alloc J B M' hm'
    exact hout.trans (ha a' (Finset.mem_univ _))
  exact best.csSup_eq.trans matchBest.csSup_eq.symm

end KCAuction

open KeychainProblem KeychainProblem.MatchingAuction

theorem solution (J : MWLMInst) (hJ : J.Valid) (B : ℕ) :
    (auction J B).Valid ∧ (auction J B).opt = J.opt ∧
      ∀ a : Fin J.b → Option (Fin J.a), ∃ M, J.IsLaminarMatching M ∧
        (auction J B).welfare a = J.weight M := ⟨KCAuction.valid J hJ B,KCAuction.optimum J B,KCAuction.from_alloc J B⟩
