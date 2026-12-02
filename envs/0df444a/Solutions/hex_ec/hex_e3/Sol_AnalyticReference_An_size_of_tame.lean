-- Prove2me | solution 1 for AnalyticReference.An.size_of_tame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:31:30.573743+00:00
-- url     : https://prove2.me/submissions/e3a16769-7367-4868-819e-e1e27b4577a3

import Definitions.hex_01.hex_eb.Def_Development_WeilBound_CoreStatements_CentralCharts_ExistsPermFirst
import Definitions.hex_4a.hex_6d.Def_Development_WeilBound_CoreStatements_CentralCharts_SmoothOnOfTame
import Theorems.hex_0d.hex_03.Thm_AnalyticReference_An_one_le_of_exp_le
import Theorems.hex_5a.hex_d9.Thm_AnalyticReference_An_exp_le_rW
import Theorems.hex_64.hex_8e.Thm_AnalyticReference_An_local_of_tame
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric
variable {n : ℕ} {X : Type} [TopologicalSpace X]
variable {A : FinHolAtlas n X} {L : LocPot X} {s : X → X → ℂ} {U : X → Set X} {ph : X → ℝ}
namespace AnalyticReference.An
theorem _root_.solution [CompactSpace X] (hn : ∀ y, logNormSec L s y ≤ 0)
    (hT : ∀ x, ∃ ψ a M, NChart A (U x) L s x ψ a M ∧ Tame a fun t => ph (ψ.symm t)) :
    ∃ C : ℝ, ∀ y ∉ bdry s, |ph y| ≤ C * Real.log (rW L s y) := by
  have key : ∀ x, ∃ (V' : Set X) (c : ℝ), IsOpen V' ∧ x ∈ V' ∧ ∀ x' ∈ V', x' ∉ bdry s →
      |ph x'| ≤ c * Real.log (rW L s x') := fun x => by
    obtain ⟨ψ, a, M, h, ht⟩ := hT x
    obtain ⟨V', c, h1, h2, -, h3⟩ := local_of_tame hn h ht
    exact ⟨V', c, h1, h2, fun x' a b => (h3 x' a b).1⟩
  choose V c h1 h2 h3 using key
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V h1 fun x _ => Set.mem_iUnion.2 ⟨x, h2 x⟩
  refine ⟨∑ x ∈ F, |c x|, fun y hy => ?_⟩
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ y))
  have := (one_le_of_exp_le (exp_le_rW hn y)).2
  refine (h3 x y hyx hy).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (by linarith))
  exact Finset.single_le_sum (f := fun x => |c x|) (fun _ _ => abs_nonneg _) hx
end AnalyticReference.An
