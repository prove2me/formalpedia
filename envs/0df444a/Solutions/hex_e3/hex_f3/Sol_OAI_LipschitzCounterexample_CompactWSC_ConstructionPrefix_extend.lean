-- Prove2me | solution 1 for OAI.LipschitzCounterexample.CompactWSC.ConstructionPrefix.extend
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T23:09:14.427207+00:00
-- url     : https://prove2.me/submissions/69cffa46-d4f4-4cc6-b21d-8fa2ac904df2

-- Generated from openai/math@1581d4c lean/OAI/Analysis/LipschitzEquivalence/DetectingSequence.lean:L37-L100
-- (upload_full_project.md Phase 4): solution for node OAI.LipschitzCounterexample.CompactWSC.ConstructionPrefix.extend. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_35.hex_5d.Def_LipschitzEquivalence
import Definitions.hex_13.hex_4b.Def_OAI_Analysis_LipschitzEquivalence_FreeSpace
import Definitions.hex_fa.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_NullSequences
import Definitions.hex_00.hex_9e.Def_OAI_Analysis_LipschitzEquivalence_WeightedGraph
import Definitions.hex_b6.hex_47.Def_OAI_Analysis_LipschitzEquivalence_Schur
import Definitions.hex_99.hex_da.Def_OAI_Analysis_LipschitzEquivalence_WeakSums
import Definitions.hex_9f.hex_3e.Def_OAI_Analysis_LipschitzEquivalence_GraphObstruction
import Definitions.hex_0b.hex_9c.Def_OAI_Analysis_LipschitzEquivalence_Localization
import Definitions.hex_ab.hex_21.Def_OAI_Analysis_LipschitzEquivalence_GraphEquivalence
import Definitions.hex_76.hex_2b.Def_OAI_Analysis_LipschitzEquivalence_HilbertDecomposition
import Definitions.hex_6b.hex_6a.Def_OAI_Analysis_LipschitzEquivalence_InverseTails
import Definitions.hex_29.hex_3b.Def_OAI_Analysis_LipschitzEquivalence_SlotRadii
import Definitions.hex_d5.hex_c0.Def_OAI_Analysis_LipschitzEquivalence_GraphEmbedding
import Definitions.hex_19.hex_dc.Def_OAI_Analysis_LipschitzEquivalence_RadialBudget
import Definitions.hex_f5.hex_cb.Def_OAI_Analysis_LipschitzEquivalence_SlotBudget
import Definitions.hex_3a.hex_37.Def_OAI_Analysis_LipschitzEquivalence_BanachAssembly
import Definitions.hex_24.hex_05.Def_OAI_Analysis_LipschitzEquivalence_GlobalInverse
import Definitions.hex_d4.hex_40.Def_OAI_Analysis_LipschitzEquivalence_MovingSlots
import Definitions.hex_9d.hex_ae.Def_OAI_Analysis_LipschitzEquivalence_FiniteApproximants
import Definitions.hex_cb.hex_84.Def_OAI_Analysis_LipschitzEquivalence_SeparatingCoordinates
import Definitions.hex_fc.hex_18.Def_OAI_Analysis_LipschitzEquivalence_SlowAngles
import Definitions.hex_2f.hex_23.Def_OAI_Analysis_LipschitzEquivalence_RotatingStages
import Definitions.hex_a1.hex_b6.Def_OAI_Analysis_LipschitzEquivalence_HilbertBijection
import Definitions.hex_1c.hex_3d.Def_OAI_Analysis_LipschitzEquivalence_LocalOrthogonality
import Definitions.hex_f9.hex_5c.Def_OAI_Analysis_LipschitzEquivalence_SeparableCoordinates
import Definitions.hex_cc.hex_7f.Def_OAI_Analysis_LipschitzEquivalence_LocalLipschitz
import Definitions.hex_c7.hex_18.Def_OAI_Analysis_LipschitzEquivalence_CompactLipschitz
import Definitions.hex_3d.hex_7d.Def_OAI_Analysis_LipschitzEquivalence_CompactLocalization
import Definitions.hex_28.hex_5a.Def_OAI_Analysis_LipschitzEquivalence_CompleteContinuity
import Definitions.hex_84.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_SupportedDuality
import Definitions.hex_c3.hex_17.Def_OAI_Analysis_LipschitzEquivalence_Multipliers
import Definitions.hex_01.hex_95.Def_OAI_Analysis_LipschitzEquivalence_FiniteReduction
import Definitions.hex_35.hex_37.Def_OAI_Analysis_LipschitzEquivalence_FiniteMultipliers
import Definitions.hex_6d.hex_45.Def_OAI_Analysis_LipschitzEquivalence_CompactSupports
import Definitions.hex_95.hex_54.Def_OAI_Analysis_LipschitzEquivalence_CompactReduction
import Definitions.hex_70.hex_16.Def_OAI_Analysis_LipschitzEquivalence_CauchyReduction
import Definitions.hex_8f.hex_c1.Def_OAI_Analysis_LipschitzEquivalence_HilbertBlocks
import Definitions.hex_a8.hex_a9.Def_OAI_Analysis_LipschitzEquivalence_SmoothHilbert
import Definitions.hex_65.hex_40.Def_OAI_Analysis_LipschitzEquivalence_MolecularApproximation
import Definitions.hex_55.hex_09.Def_OAI_Analysis_LipschitzEquivalence_FiniteRows
import Definitions.hex_84.hex_6e.Def_OAI_Analysis_LipschitzEquivalence_SmoothCalculus
import Definitions.hex_61.hex_5f.Def_OAI_Analysis_LipschitzEquivalence_EnergyEstimates
import Definitions.hex_22.hex_f3.Def_OAI_Analysis_LipschitzEquivalence_SmoothRows
import Definitions.hex_56.hex_aa.Def_OAI_Analysis_LipschitzEquivalence_BlockSelection
import Definitions.hex_0d.hex_6c.Def_OAI_Analysis_LipschitzEquivalence_SmoothMultiplier
import Definitions.hex_88.hex_13.Def_OAI_Analysis_LipschitzEquivalence_DetectingSequence
import Theorems.hex_e2.hex_ee.Thm_OAI_LipschitzCounterexample_CompactWSC_selection_step

-- ---- from OAI.Analysis.LipschitzEquivalence.DetectingSequence ----
namespace OAI

universe uH

noncomputable section
namespace LipschitzCounterexample.CompactWSC
open scoped ContDiff BigOperators NNReal Topology
open Set Filter FreeSpace
variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem damping_congr (n : ℕ) {z z' : ℕ → Smooth H}
    (h : ∀ i < n, z i = z' i) (x : H) :
    damping (Finset.range n) z x = damping (Finset.range n) z' x := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

namespace ConstructionPrefix
variable {K Q : Set H} {C ρ α : ℝ} {μ : ℕ → Space H} {ε η : ℕ → ℝ}

theorem extend (hQ : IsCompact Q) (hC : 0 ≤ C) (hα : 0 < α)
    (hε : ∀ i, 0 < ε i) (hη : ∀ i, 0 < η i) {n : ℕ}
    (p : ConstructionPrefix K Q C ρ α μ ε η n) :
    ∃ q : ConstructionPrefix K Q C ρ α μ ε η (n+1),
      ∀ i < n, q.z i = p.z i ∧ q.w i = p.w i ∧ q.a i = p.a i := by
  classical
  obtain ⟨f,w,a,hf,hf0,hw0,hPa,hhigh,herr,hrich⟩ :=
    selection_step hQ hC hα _ p.rich (fun i : Fin n => p.z i)
      (fun i => p.lip i i.isLt) (hε n) (hη n)
  let z' := Function.update p.z n f
  let w' := Function.update p.w n w
  let a' := Function.update p.a n a
  have hz (i : ℕ) (hi : i < n) : z' i = p.z i := Function.update_of_ne (by omega) _ _
  have hw (i : ℕ) (hi : i < n) : w' i = p.w i := Function.update_of_ne (by omega) _ _
  have ha (i : ℕ) (hi : i < n) : a' i = p.a i := Function.update_of_ne (by omega) _ _
  have hzn : z' n = f := by simp [z']
  have hwn : w' n = w := by simp [w']
  have han : a' n = a := by simp [a']
  refine ⟨{
    z := z'
    w := w'
    a := a'
    lip := ?_
    zero := ?_
    high := ?_
    mass := ?_
    error := ?_
    rich := ?_ },fun i hi => ⟨hz i hi,hw i hi,ha i hi⟩⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · rw [hz i hi]; exact p.lip i hi
    · rw [hzn]; exact hf
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · rw [hz i hi,hw i hi]; exact p.zero i hi
    · rw [hzn,hwn]; exact ⟨hf0,hw0⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · rw [hz i hi,ha i hi]; exact p.high i hi
    · rw [hzn,han]; exact hhigh
  · intro i j hji hi
    have hj : j < n := by omega
    rw [hz j hj]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · rw [ha i hi]; exact p.mass i j hji hi
    · rw [han]; exact hPa j hj
  · intro i hi x hx
    have hd : damping (Finset.range i) z' x = damping (Finset.range i) p.z x :=
      damping_congr i (fun j hj => hz j (by omega)) x
    rw [hd]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · rw [hz i hi,hw i hi]; exact p.error i hi x hx
    · rw [hzn,hwn]
      have he := herr x hx
      have hprod := Fin.prod_univ_eq_prod_range (fun j => 1-‖Smooth.grad x (p.z j)‖) i
      change ‖Smooth.grad x w-(∏ j : Fin i, (1-‖Smooth.grad x (p.z j)‖)) • Smooth.grad x f‖ ≤ ε i at he
      rw [hprod] at he
      exact he
  · intro N
    obtain ⟨v,hv,hP⟩ := hrich N
    refine ⟨v,hv,fun i j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
    · rw [hz j hj]; exact (hP i).1 j hj
    · rw [hzn]; exact (hP i).2

end ConstructionPrefix

end LipschitzCounterexample.CompactWSC
end

end OAI

-- ---- platform node ----
open OAI OAI.LipschitzCounterexample OAI.LipschitzCounterexample.CompactWSC OAI.LipschitzCounterexample.CompactWSC.ConstructionPrefix
open scoped ContDiff BigOperators NNReal Topology
open Set Filter FreeSpace


theorem solution.{uH} : type_of% @_root_.OAI.LipschitzCounterexample.CompactWSC.ConstructionPrefix.extend.{uH} := @_root_.OAI.LipschitzCounterexample.CompactWSC.ConstructionPrefix.extend.{uH}
