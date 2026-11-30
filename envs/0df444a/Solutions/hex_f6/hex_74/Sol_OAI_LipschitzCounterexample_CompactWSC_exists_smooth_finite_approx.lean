-- Prove2me | solution 1 for OAI.LipschitzCounterexample.CompactWSC.exists_smooth_finite_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T22:32:19.735032+00:00
-- url     : https://prove2.me/submissions/229bb619-bf46-4902-a6c4-b7e1ab2f2ea9

-- Generated from openai/math@1581d4c lean/OAI/Analysis/LipschitzEquivalence/SmoothHilbert.lean:L179-L202
-- (upload_full_project.md Phase 4): solution for node OAI.LipschitzCounterexample.CompactWSC.exists_smooth_finite_approx. The node keeps its source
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
import Theorems.hex_04.hex_80.Thm_OAI_LipschitzCounterexample_CompactWSC_exists_smooth_finite_min

-- ---- from OAI.Analysis.LipschitzEquivalence.SmoothHilbert ----
namespace OAI

universe uH uX

noncomputable section
namespace LipschitzCounterexample.CompactWSC
open Filter Topology
open scoped NNReal ContDiff
variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem exists_smooth_finite_approx (S : Finset H) (hS : (0 : H) ∈ S)
    (f : H → ℝ) (hf0 : f 0 = 0)
    (hf : ∀ p ∈ S, ∀ q ∈ S, |f p-f q| ≤ dist p q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : H → ℝ, ContDiff ℝ ∞ g ∧ LipschitzWith 1 g ∧ g 0 = 0 ∧
      ∀ p ∈ S, |g p-f p| < ε := by
  let δ := ε/((S.card : ℝ)+2)
  have hden : 0 < (S.card : ℝ)+2 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hid : ((S.card : ℝ)+2)*δ = ε := mul_div_cancel₀ ε hden.ne'
  obtain ⟨g,hg,hgL,hlo,hup⟩ := exists_smooth_finite_min S hS f hf δ hδ S (by rfl)
  have hgL' : LipschitzWith 1 (fun x => g x-g 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_right] using hgL.dist_le_mul x y
  refine ⟨fun x => g x-g 0,hg.sub contDiff_const,hgL',by simp,?_⟩
  intro p hp
  have h₁ := hlo p hp
  have h₂ := hup p hp
  have h₃ := hlo 0 hS
  have h₄ := hup 0 hS
  rw [hf0] at h₃ h₄
  rw [abs_lt]
  constructor <;> nlinarith

end LipschitzCounterexample.CompactWSC
end

end OAI

-- ---- platform node ----
open OAI OAI.LipschitzCounterexample OAI.LipschitzCounterexample.CompactWSC
open Filter Topology
open scoped NNReal ContDiff


theorem solution.{uH} : type_of% @_root_.OAI.LipschitzCounterexample.CompactWSC.exists_smooth_finite_approx.{uH} := @_root_.OAI.LipschitzCounterexample.CompactWSC.exists_smooth_finite_approx.{uH}
