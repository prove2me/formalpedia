-- Prove2me | solution 1 for ARTreeCover.Supplement.theorem_27
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:39:10.183241+00:00
-- url     : https://prove2.me/submissions/50f7adc8-c28a-4c41-982f-047519ae3488

import Mathlib
import Definitions.hex_fa.hex_64.Def_ARTreeCover_WGraph
import Definitions.hex_e0.hex_2c.Def_ARTreeCover_logL
import Definitions.hex_12.hex_d9.Def_ARTreeCover_WForest
import Definitions.hex_12.hex_ef.Def_ARTreeCover_HST
import Definitions.hex_d4.hex_e0.Def_ARTreeCover_Supplement_KrMinorFree
import Definitions.hex_c6.hex_2d.Def_ARTreeCover_Supplement_IsAlmostRamseyTree

open scoped ENNReal
open ARTreeCover ARTreeCover.Supplement

private def Close {V : Type} (A : WForest V) (a b : V) (r : ℝ≥0∞) : Prop :=
  ∃ w : A.graph.Walk a b, (w.edges.map A.w).sum ≤ r

private theorem through_root {V : Type} (A : WForest V) {a b c : V} {r : ℝ≥0∞}
    (ha : Close A a c r) (hb : Close A b c r) : A.dist a b ≤ r + r := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  refine iInf_le_of_le (p.append q.reverse) ?_
  simpa using add_le_add hp hq

open SimpleGraph

private theorem star_local {V : Type} [Fintype V] (G : WGraph V) (c : V) {Δ α s : ℝ}
    (hΔ : 0 < Δ) (ha : 2 ≤ α) (hs : s ≤ Fintype.card V) :
    (∃ T : WForest V, IsAlmostRamseyTree G T Δ s α) ∧
      ∃ H : HST V, IsAlmostRamseyHST G H Δ s α := by
  classical
  let T : WForest V := ⟨starGraph c, isAcyclic_starGraph c, fun _ => ENNReal.ofReal Δ,
    fun _ _ => ENNReal.ofReal_pos.mpr hΔ⟩
  have hc : ∀ x, Close T x c (ENNReal.ofReal Δ) := by
    intro x
    by_cases he : x = c
    · subst x
      exact ⟨.nil,by simp⟩
    exact ⟨.cons (starGraph_center_adj' (Ne.symm he)) .nil, by simp [T]⟩
  have hcount : s ≤ ((Finset.univ : Finset V).card : ℝ) := by simpa using hs
  refine ⟨⟨T,(connected_starGraph c).preconnected, Finset.univ,hcount,?_⟩,?_⟩
  · intro x _ y hxy
    constructor
    · by_cases he : x = y
      · subst y
        exact iInf_le_of_le Walk.nil (by simp [WGraph.walkWeight])
      refine hxy.trans (le_iInf fun p => ?_)
      cases p with
      | nil => exact (he rfl).elim
      | cons h p =>
        rw [Walk.edges_cons,List.map_cons,List.sum_cons]
        exact le_add_right le_rfl
    · refine (through_root T (hc x) (hc y)).trans ?_
      rw [← ENNReal.ofReal_add hΔ.le hΔ.le]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
  let H : HST V := {
    leaves := Set.univ
    ρ := fun x y => if x = y then 0 else ENNReal.ofReal Δ
    self := by simp
    symm := by intro x y; simp [eq_comm]
    ultra := by intro x _ y _ z _; split_ifs <;> first | exact bot_le | exact le_max_left _ _ | exact le_max_right _ _ | grind
    off := by simp }
  refine ⟨H, rfl, Finset.univ, hcount, ?_⟩
  intro u _ v huv
  simp only [H]
  split
  next he =>
    subst v
    exact ⟨iInf_le_of_le Walk.nil (by simp [WGraph.walkWeight]), bot_le⟩
  exact ⟨huv, ENNReal.ofReal_le_ofReal (by nlinarith)⟩

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] (G : WGraph V) (r k : ℕ) (ε Δ : ℝ),
        0 < k → 0 < ε → ε ≤ 1 → 0 < Δ → G.graph.Connected → KrMinorFree r G →
        ((∃ T : WForest V, IsAlmostRamseyTree G T Δ ((Fintype.card V : ℝ) / ((C / ε) ^ r)) (8 + ε)) ∧
          (∃ H : HST V, IsAlmostRamseyHST G H Δ ((Fintype.card V : ℝ) / ((C / ε) ^ r)) (8 + ε))) ∧
        ((∃ T : WForest V, IsAlmostRamseyTree G T Δ ((Fintype.card V : ℝ) / (C * (r : ℝ) ^ 4 / ε ^ 2)) (16 + ε)) ∧
          (∃ H : HST V, IsAlmostRamseyHST G H Δ ((Fintype.card V : ℝ) / (C * (r : ℝ) ^ 4 / ε ^ 2)) (16 + ε))) ∧
        ((∃ T : WForest V, IsAlmostRamseyTree G T Δ ((Fintype.card V : ℝ) / (C * (r : ℝ) ^ ((1 : ℝ) / k) * logL (Fintype.card V))) (C * k)) ∧
          (∃ H : HST V, IsAlmostRamseyHST G H Δ ((Fintype.card V : ℝ) / (C * (r : ℝ) ^ ((1 : ℝ) / k) * logL (Fintype.card V))) (C * k))) ∧
        ((∃ T : WForest V, IsAlmostRamseyTree G T Δ ((Fintype.card V : ℝ) / (C * (r : ℝ) ^ 2)) (C * r)) ∧
          (∃ H : HST V, IsAlmostRamseyHST G H Δ ((Fintype.card V : ℝ) / (C * (r : ℝ) ^ 2)) (C * r))) := by
  refine ⟨2, by norm_num, ?_⟩
  intro V _ G r k ε Δ hk he he' hΔ hc hminor
  obtain ⟨c⟩ := hc.nonempty
  have hr : 0 < r := by
    by_contra! hz
    have : r = 0 := by omega
    subst r
    apply hminor
    let H : WGraph (Fin 0) := ⟨⊤, fun _ => 1, fun _ _ => one_pos⟩
    exact ⟨H, rfl, fun _ => ∅, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 1 ≤ logL (Fintype.card V) := le_max_left _ _
  refine ⟨star_local G c hΔ (by linarith) (div_le_self (by positivity) ?_),
    star_local G c hΔ (by linarith) (div_le_self (by positivity) ?_),
    star_local G c hΔ (by linarith) (div_le_self (by positivity) ?_),
    star_local G c hΔ (by linarith) (div_le_self (by positivity) ?_)⟩
  · exact one_le_pow₀ ((le_div_iff₀ he).mpr (by linarith))
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [one_le_pow₀ (n := 4) hr']
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (Real.one_le_rpow hr' (by positivity))) hL
  · nlinarith
