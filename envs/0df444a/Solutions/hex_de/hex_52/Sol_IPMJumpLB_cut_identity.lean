-- Prove2me | solution 1 for IPMJumpLB.cut_identity
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T15:33:32.874555+00:00
-- url     : https://prove2.me/submissions/634e44d2-9f84-4599-a936-2253f0330f2f

import Mathlib
import Definitions.hex_e0.hex_0e.Def_IPMJumpLB_FlowInstance
import Definitions.hex_9d.hex_b6.Def_IPMJumpLB_IsFlowFeasible
import Definitions.hex_bb.hex_42.Def_IPMJumpLB_VertexU
import Definitions.hex_de.hex_ca.Def_IPMJumpLB_ArcU
import Definitions.hex_78.hex_fa.Def_IPMJumpLB_nHat
import Definitions.hex_e3.hex_25.Def_IPMJumpLB_unitSSSP
import Definitions.hex_db.hex_31.Def_IPMJumpLB_shortcutInFlow
import Definitions.hex_88.hex_97.Def_IPMJumpLB_shortcutOutFlow

open IPMJumpLB

lemma cutId_sum_arcU (b k : ℕ) (g : ArcU b k → ℝ) :
    ∑ e, g e = ∑ i, g (.fwd i) + ∑ i, g (.bwd i) + ∑ j, g (.scIn j) + ∑ j, g (.scOut j) +
      ∑ i, ∑ t, g (.leafArc i t) + ∑ t, g (.extraLeafArc t) := by
  rw [← (ArcU.equivSum b k).symm.sum_comp]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc]
  rfl

lemma cutId_sum_single {k : ℕ} (g : Fin k → ℝ) (a : Fin k) (P : Fin k → Prop) [DecidablePred P]
    (hP : ∀ x, P x ↔ x = a) : (∑ x, if P x then g x else 0) = g a := by
  simp_rw [hP]; simp

lemma cutId_cons (b k : ℕ) (f : ArcU b k → ℝ) (hf : IsFlowFeasible (unitSSSP b k) f)
    (u : VertexU b k) :
    (∑ e, if (unitSSSP b k).tail e = u then f e else 0)
      - (∑ e, if (unitSSSP b k).head e = u then f e else 0) = (unitSSSP b k).demand u := by
  have := hf u
  simp only [Finset.sum_filter] at this
  exact this

lemma cutId_scIn (b k : ℕ) (f : ArcU b k → ℝ) (hf : IsFlowFeasible (unitSSSP b k) f)
    (j : Fin ((b - 2) * k ^ 2)) : f (.scOut j) - f (.scIn j) = -1 := by
  have := cutId_cons b k f hf (.shortcut j)
  rw [cutId_sum_arcU, cutId_sum_arcU] at this
  simpa [unitSSSP] using this

lemma cutId_leaf (b k : ℕ) (f : ArcU b k → ℝ) (hf : IsFlowFeasible (unitSSSP b k) f)
    (i : Fin k) (t : Fin (k - 1)) : f (.leafArc i t) = 1 := by
  have := cutId_cons b k f hf (.leaf i t)
  rw [cutId_sum_arcU, cutId_sum_arcU] at this
  simpa [unitSSSP, ite_and, Finset.sum_ite_eq'] using this

lemma cutId_path0 (b k : ℕ) (f : ArcU b k → ℝ) (hf : IsFlowFeasible (unitSSSP b k) f)
    (hk : 0 < k) :
    f (.fwd ⟨0, hk⟩) - f (.bwd ⟨0, hk⟩) + shortcutInFlow b k f = (b : ℝ) * (k : ℝ) ^ 2 := by
  have := cutId_cons b k f hf (.path 0)
  rw [cutId_sum_arcU, cutId_sum_arcU] at this
  simp [unitSSSP, hk.ne'] at this
  rw [cutId_sum_single (fun x => f (.fwd x)) ⟨0, hk⟩ _ (fun x => by simp [Fin.ext_iff]),
    cutId_sum_single (fun x => f (.bwd x)) ⟨0, hk⟩ _ (fun x => by simp [Fin.ext_iff])] at this
  simp only [nHat, shortcutInFlow] at this ⊢
  push_cast at this
  linarith

lemma cutId_pathSucc (b k : ℕ) (f : ArcU b k → ℝ) (hf : IsFlowFeasible (unitSSSP b k) f)
    (m : ℕ) (hm : m + 1 < k) :
    f (.fwd ⟨m+1, hm⟩) - f (.bwd ⟨m+1, hm⟩) = f (.fwd ⟨m, by omega⟩) - f (.bwd ⟨m, by omega⟩) - k := by
  have := cutId_cons b k f hf (.path ⟨m+1, by omega⟩)
  rw [cutId_sum_arcU, cutId_sum_arcU] at this
  simp [unitSSSP] at this
  have hlast : ¬ (Fin.last k = ⟨m + 1, by omega⟩) := by simp [Fin.ext_iff]; omega
  simp only [hlast, if_false] at this
  rw [cutId_sum_single (fun x => f (.fwd x)) ⟨m + 1, hm⟩ _ (fun x => by simp [Fin.ext_iff]),
    cutId_sum_single (fun x => f (.bwd x)) ⟨m, by omega⟩ _ (fun x => by simp [Fin.ext_iff]),
    cutId_sum_single (fun x => ∑ t, f (.leafArc x t)) ⟨m, by omega⟩ _
      (fun x => by simp [Fin.ext_iff]),
    cutId_sum_single (fun x => f (.fwd x)) ⟨m, by omega⟩ _ (fun x => by simp [Fin.ext_iff]),
    cutId_sum_single (fun x => f (.bwd x)) ⟨m + 1, hm⟩ _ (fun x => by simp [Fin.ext_iff])] at this
  simp only [cutId_leaf b k f hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at this
  rw [Nat.cast_sub (by omega)] at this
  push_cast at this
  linarith

lemma cutId_main (b k : ℕ) (f : ArcU b k → ℝ) (hf : IsFlowFeasible (unitSSSP b k) f) :
    ∀ (m : ℕ) (hm : m < k), f (.fwd ⟨m, hm⟩) - f (.bwd ⟨m, hm⟩) + shortcutInFlow b k f =
      (b : ℝ) * (k : ℝ) ^ 2 - (k : ℝ) * m
  | 0, hm => by simpa using cutId_path0 b k f hf hm
  | m + 1, hm => by
      have := cutId_main b k f hf m (by omega)
      rw [cutId_pathSucc b k f hf m hm]
      push_cast
      linarith

lemma cutId_shortcut (b k : ℕ) (hb2 : 2 ≤ b) (f : ArcU b k → ℝ)
    (hf : IsFlowFeasible (unitSSSP b k) f) :
    shortcutInFlow b k f = shortcutOutFlow b k f + ((b : ℝ) - 2) * (k : ℝ) ^ 2 := by
  have h : ∀ j, f (.scIn j) = f (.scOut j) + 1 := fun j => by
    have := cutId_scIn b k f hf j; linarith
  simp only [shortcutInFlow, shortcutOutFlow, h, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Nat.cast_mul, Nat.cast_sub hb2]
  push_cast
  ring

theorem solution (b k : ℕ) (hb2 : 2 ≤ b) (f : ArcU b k → ℝ)
    (hf : IsFlowFeasible (unitSSSP b k) f) (i : Fin k) :
    f (.fwd i) - f (.bwd i) + shortcutInFlow b k f = (b : ℝ) * (k : ℝ) ^ 2 - (k : ℝ) * (i : ℕ) ∧
      f (.fwd i) - f (.bwd i) = 2 * (k : ℝ) ^ 2 - (k : ℝ) * (i : ℕ) - shortcutOutFlow b k f := by
  have h1 := cutId_main b k f hf i.1 i.2
  have h2 := cutId_shortcut b k hb2 f hf
  exact ⟨h1, by linarith⟩
