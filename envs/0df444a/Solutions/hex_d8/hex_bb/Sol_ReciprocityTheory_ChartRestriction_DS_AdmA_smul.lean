-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.AdmA.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:02:38.259538+00:00
-- url     : https://prove2.me/submissions/d99675e4-26f0-46b2-a32f-9d9dd558eae8

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_7a.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_NormSubOneLeOfHsdA
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS
namespace AdmA
theorem _root_.solution {U : Set (Matrix (Fin n) (Fin n) ℂ)} {α : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hα : AdmA ε U α) (c : ℂ) : AdmA ε U (c • α) := by
  obtain ⟨h1, h2, h3, h4⟩ := hα
  refine ⟨h1.const_smul c, h2.mono (Function.support_const_smul_subset c α),
    (closure_mono (Function.support_const_smul_subset c α)).trans h3, fun k hk g => ?_⟩
  show c • α (k * g * star k) = c • α g
  rw [h4 k hk g]
end AdmA
end ReciprocityTheory.ChartRestriction.DS
