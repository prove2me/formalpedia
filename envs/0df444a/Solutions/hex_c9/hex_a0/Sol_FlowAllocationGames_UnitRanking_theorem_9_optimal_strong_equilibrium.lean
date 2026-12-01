-- Prove2me | solution 1 for FlowAllocationGames.UnitRanking.theorem_9_optimal_strong_equilibrium
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:21:27.896207+00:00
-- url     : https://prove2.me/submissions/09a7b2b5-7f9b-446a-b7ce-298f9fe55273
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_bb.hex_f1.Thm_FlowAllocationGames_UnitRanking_maxCirc_spec
import Theorems.hex_bf.hex_81.Thm_FlowAllocationGames_UnitRanking_max_circulation_upper_bound
import Theorems.hex_2f.hex_b8.Thm_FlowAllocationGames_UnitRanking_clearing_thresholdProfile_eq
import Theorems.hex_3c.hex_32.Thm_FlowAllocationGames_UnitRanking_thresholdProfile_isUnitRanking
import Theorems.hex_55.hex_74.Thm_FlowAllocationGames_UnitRanking_deviation_chain_step
import Theorems.hex_c0.hex_6c.Thm_FlowAllocationGames_UnitRanking_no_increasing_cycle
import Theorems.hex_cf.hex_22.Thm_FlowAllocationGames_UnitRanking_clearing_isFeasible_greatest
import Definitions.hex_3a.hex_bd.Def_FlowAllocationGames_UnitRanking_Game
import Definitions.hex_74.hex_07.Def_FlowAllocationGames_UnitRanking_Profile
import Definitions.hex_58.hex_0d.Def_FlowAllocationGames_UnitRanking_IsUnitRankingProfile
import Definitions.hex_95.hex_a5.Def_FlowAllocationGames_UnitRanking_totalFlow
import Definitions.hex_82.hex_e8.Def_FlowAllocationGames_UnitRanking_IsStrongEquilibrium
import Definitions.hex_31.hex_1b.Def_FlowAllocationGames_UnitRanking_IsValidThreshold
import Definitions.hex_a9.hex_7a.Def_FlowAllocationGames_UnitRanking_thresholdProfile
import Definitions.hex_d8.hex_9f.Def_FlowAllocationGames_UnitRanking_inputSize
import Definitions.hex_b6.hex_3f.Def_FlowAllocationGames_UnitRanking_reprSize
import Definitions.hex_ba.hex_aa.Def_FlowAllocationGames_UnitRanking_computeSE

namespace FlowAllocationGames.UnitRanking

lemma forIn_tick_run {α : Type} (l : List α) (g : α → ℕ) (s : Cost) :
    (forIn l PUnit.unit (fun e (_ : PUnit) => do
        tick (g e)
        pure (ForInStep.yield PUnit.unit)) : StateM Cost PUnit).run s =
      (PUnit.unit, ⟨s.bits + (l.map g).sum, s.ops + l.length⟩) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have h1 : (tick (g a)).run s = ((), ⟨s.bits + g a, s.ops + 1⟩) := rfl
    simp only [List.forIn_cons, StateT.run_bind, h1, StateT.run_pure]
    refine (ih _).trans ?_
    simp only [List.map_cons, List.sum_cons, List.length_cons, Prod.mk.injEq, Cost.mk.injEq]
    change (PUnit.unit, (⟨s.bits + g a + (List.map g l).sum, s.ops + 1 + l.length⟩ : Cost)) = _
    simp only [Prod.mk.injEq, Cost.mk.injEq, true_and]
    omega

lemma computeSE_run {n m : ℕ} (Γ : Game n m) :
    (computeSE Γ).run ⟨0, 0⟩ =
      ((List.finRange m, ((maxCirc Γ).run ⟨0, 0⟩).1.flow),
        ⟨((maxCirc Γ).run ⟨0, 0⟩).2.bits + ∑ e, bitSize (((maxCirc Γ).run ⟨0, 0⟩).1.flow e),
         ((maxCirc Γ).run ⟨0, 0⟩).2.ops + m⟩) := by
  unfold computeSE
  rcases h : (maxCirc Γ).run ⟨0, 0⟩ with ⟨x, s⟩
  have hf := forIn_tick_run (List.finRange m) (fun e => bitSize (x.flow e)) s
  simp only [StateT.run_bind, h]
  change (StateT.run (forIn (List.finRange m) PUnit.unit fun e (_ : PUnit) => do
      tick (bitSize (x.flow e))
      pure (ForInStep.yield PUnit.unit)) s >>= fun p_1 =>
        StateT.run (pure (List.finRange m, x.flow)) p_1.2 : Id _) = _
  rw [hf]
  change ((List.finRange m, x.flow), (⟨s.bits + ((List.finRange m).map
    (fun e => bitSize (x.flow e))).sum, s.ops + (List.finRange m).length⟩ : Cost)) = _
  rw [List.length_finRange, ← Fin.sum_univ_def]

lemma deviate_isUnitRanking {n m : ℕ} (Γ : Game n m) (a a' : Profile m)
    (ha : IsUnitRankingProfile Γ a) (ha' : IsUnitRankingProfile Γ a') (C : Finset (Fin n)) :
    IsUnitRankingProfile Γ (deviate Γ a C a') := by
  have key : ∀ v y, ∑ e ∈ Finset.univ.filter (fun e => Γ.tail e = v), deviate Γ a C a' e y =
      if v ∈ C then ∑ e ∈ Finset.univ.filter (fun e => Γ.tail e = v), a' e y
      else ∑ e ∈ Finset.univ.filter (fun e => Γ.tail e = v), a e y := by
    intro v y
    split_ifs with hv
    · refine Finset.sum_congr rfl fun e he => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp [deviate, he, hv]
    · refine Finset.sum_congr rfl fun e he => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp [deviate, he, hv]
  refine ⟨⟨fun e y => ?_, fun v y => ?_, fun e => ?_⟩, fun v y => ?_⟩
  · unfold deviate; split_ifs
    · exact ha'.1.1 e y
    · exact ha.1.1 e y
  · rw [key]; split_ifs
    · exact ha'.1.2.1 v y
    · exact ha.1.2.1 v y
  · unfold deviate; split_ifs
    · exact ha'.1.2.2 e
    · exact ha.1.2.2 e
  · rw [key]; split_ifs
    · exact ha'.2 v y
    · exact ha.2 v y

lemma bitSize_mono {a b : ℕ} (h : a ≤ b) : bitSize a ≤ bitSize b := by
  unfold bitSize; have := Nat.size_le_size h; omega

end FlowAllocationGames.UnitRanking

open FlowAllocationGames.UnitRanking

theorem solution :
    ∃ C k : ℕ, ∀ {n m : ℕ} (Γ : Game n m),
      IsValidThreshold Γ ((computeSE Γ).run ⟨0, 0⟩).1 ∧
      IsStrongEquilibrium Γ (thresholdProfile Γ ((computeSE Γ).run ⟨0, 0⟩).1) ∧
      (∀ a : Profile m, IsUnitRankingProfile Γ a →
        totalFlow Γ a ≤ totalFlow Γ (thresholdProfile Γ ((computeSE Γ).run ⟨0, 0⟩).1)) ∧
      ((computeSE Γ).run ⟨0, 0⟩).2.bits ≤ C * (inputSize Γ + 1) ^ k ∧
      ((computeSE Γ).run ⟨0, 0⟩).2.ops ≤ C * (n + m + 1) ^ k ∧
      reprSize ((computeSE Γ).run ⟨0, 0⟩).1 ≤ C * (inputSize Γ + 1) ^ k := by
  obtain ⟨C, k, hspec⟩ := maxCirc_spec
  refine ⟨C + 1, k + 2, fun {n m} Γ => ?_⟩
  obtain ⟨hx, hbits, hops⟩ := hspec Γ
  rw [computeSE_run]
  set x := ((maxCirc Γ).run ⟨0, 0⟩).1 with hxdef
  have hperm : (List.finRange m).Perm (List.finRange m) := List.Perm.refl _
  have hvalid : IsValidThreshold Γ (List.finRange m, x.flow) := ⟨hperm, hx.1.1⟩
  have hclr : clearing Γ (thresholdProfile Γ (List.finRange m, x.flow)) = x.flow :=
    clearing_thresholdProfile_eq Γ x hx _ hperm
  obtain ⟨hur, hrepr⟩ := (thresholdProfile_isUnitRanking Γ).1 _ hvalid
  have hub := max_circulation_upper_bound Γ x hx
  set I := inputSize Γ with hI
  have hsumbit : ∑ e, bitSize (x.flow e) ≤ I := by
    calc ∑ e, bitSize (x.flow e) ≤ ∑ e, bitSize (Γ.c e) :=
          Finset.sum_le_sum fun e _ => bitSize_mono (hx.1.1 e)
      _ ≤ I := by rw [hI]; unfold inputSize; omega
  have hpow1 : ∀ t : ℕ, t ≤ t + 1 := fun t => Nat.le_succ t
  have hI2 : (I + 1) ^ 2 ≤ (I + 1) ^ (k + 2) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hIk : (I + 1) ^ k ≤ (I + 1) ^ (k + 2) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hNk : (n + m + 1) ^ k ≤ (n + m + 1) ^ (k + 2) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hN1 : (n + m + 1) ≤ (n + m + 1) ^ (k + 2) := by
    calc n + m + 1 = (n + m + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hIsq : I ≤ (I + 1) ^ 2 := by nlinarith
  refine ⟨hvalid, ⟨hur, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- strong equilibrium
    intro Cl hCl a' ha' hall
    set a := thresholdProfile Γ (List.finRange m, x.flow)
    have hdev := deviate_isUnitRanking Γ a a' hur ha' Cl
    set f' := clearing Γ (deviate Γ a Cl a')
    have hf'feas := (clearing_isFeasible_greatest Γ _ hdev.1).1
    have hf'cap : ∀ e, f' e ≤ Γ.c e := fun e =>
      (hf'feas e).trans_le (hdev.1.1 e _)
    apply no_increasing_cycle Γ x hx f' hf'cap
    constructor
    · obtain ⟨v, hv⟩ := hCl
      obtain ⟨e, -, he⟩ := deviation_chain_step Γ a a' hur ha' Cl v (Or.inl ⟨hv, hall v hv⟩)
      rw [hclr] at he
      exact ⟨e, he⟩
    · intro e he
      by_cases hv : Γ.tail e ∈ Cl
      · obtain ⟨e', h1, h2⟩ := deviation_chain_step Γ a a' hur ha' Cl (Γ.tail e)
          (Or.inl ⟨hv, hall _ hv⟩)
        rw [hclr] at h2
        exact ⟨e', h1, h2⟩
      · obtain ⟨e', h1, h2⟩ := deviation_chain_step Γ a a' hur ha' Cl (Γ.tail e)
          (Or.inr ⟨hv, e, rfl, by rw [hclr]; exact he⟩)
        rw [hclr] at h2
        exact ⟨e', h1, h2⟩
  · intro a ha
    have h1 := hub.2.2 a ha
    have h2 : totalFlow Γ (thresholdProfile Γ (List.finRange m, x.flow)) = ∑ e, x.flow e := by
      unfold totalFlow; rw [hclr]
    rw [h2]; exact h1
  · -- bits
    show ((maxCirc Γ).run ⟨0, 0⟩).2.bits + ∑ e, bitSize (x.flow e) ≤ (C + 1) * (I + 1) ^ (k + 2)
    have : C * (I + 1) ^ k ≤ C * (I + 1) ^ (k + 2) := Nat.mul_le_mul_left _ hIk
    nlinarith
  · show ((maxCirc Γ).run ⟨0, 0⟩).2.ops + m ≤ (C + 1) * (n + m + 1) ^ (k + 2)
    have : C * (n + m + 1) ^ k ≤ C * (n + m + 1) ^ (k + 2) := Nat.mul_le_mul_left _ hNk
    nlinarith
  · show reprSize (List.finRange m, x.flow) ≤ (C + 1) * (I + 1) ^ (k + 2)
    nlinarith

