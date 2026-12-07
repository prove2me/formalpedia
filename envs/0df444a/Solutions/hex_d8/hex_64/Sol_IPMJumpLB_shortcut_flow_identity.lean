-- Prove2me | solution 1 for IPMJumpLB.shortcut_flow_identity
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T15:36:57.819844+00:00
-- url     : https://prove2.me/submissions/646b3896-c62b-46f8-94ee-6318653c8817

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

lemma sfi_sum_arcU (b k : ℕ) (g : ArcU b k → ℝ) :
    ∑ e, g e = ∑ i, g (.fwd i) + ∑ i, g (.bwd i) + ∑ j, g (.scIn j) + ∑ j, g (.scOut j) +
      ∑ i, ∑ t, g (.leafArc i t) + ∑ t, g (.extraLeafArc t) := by
  rw [← (ArcU.equivSum b k).symm.sum_comp]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc]
  rfl

lemma sfi_cons (b k : ℕ) (f : ArcU b k → ℝ) (hf : IsFlowFeasible (unitSSSP b k) f)
    (u : VertexU b k) :
    (∑ e, if (unitSSSP b k).tail e = u then f e else 0)
      - (∑ e, if (unitSSSP b k).head e = u then f e else 0) = (unitSSSP b k).demand u := by
  have := hf u
  simp only [Finset.sum_filter] at this
  exact this

lemma sfi_scIn (b k : ℕ) (f : ArcU b k → ℝ) (hf : IsFlowFeasible (unitSSSP b k) f)
    (j : Fin ((b - 2) * k ^ 2)) : f (.scOut j) - f (.scIn j) = -1 := by
  have := sfi_cons b k f hf (.shortcut j)
  rw [sfi_sum_arcU, sfi_sum_arcU] at this
  simpa [unitSSSP] using this

lemma sfi_leaf (b k : ℕ) (f : ArcU b k → ℝ) (hf : IsFlowFeasible (unitSSSP b k) f)
    (i : Fin k) (t : Fin (k - 1)) : f (.leafArc i t) = 1 := by
  have := sfi_cons b k f hf (.leaf i t)
  rw [sfi_sum_arcU, sfi_sum_arcU] at this
  simpa [unitSSSP, ite_and, Finset.sum_ite_eq'] using this

lemma sfi_extraLeaf (b k : ℕ) (f : ArcU b k → ℝ) (hf : IsFlowFeasible (unitSSSP b k) f)
    (t : Fin (k ^ 2)) : f (.extraLeafArc t) = 1 := by
  have := sfi_cons b k f hf (.extraLeaf t)
  rw [sfi_sum_arcU, sfi_sum_arcU] at this
  simpa [unitSSSP, Finset.sum_ite_eq'] using this

theorem solution (b k : ℕ) (f : ArcU b k → ℝ)
    (hf : IsFlowFeasible (unitSSSP b k) f) :
    (∀ i t, f (.leafArc i t) = 1) ∧ (∀ t, f (.extraLeafArc t) = 1) ∧
      (∀ j, f (.scIn j) = f (.scOut j) + 1) ∧
      shortcutInFlow b k f = shortcutOutFlow b k f + (((b - 2) * k ^ 2 : ℕ) : ℝ) := by
  have h : ∀ j, f (.scIn j) = f (.scOut j) + 1 := fun j => by
    have := sfi_scIn b k f hf j; linarith
  refine ⟨sfi_leaf b k f hf, sfi_extraLeaf b k f hf, h, ?_⟩
  simp only [shortcutInFlow, shortcutOutFlow, h, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
