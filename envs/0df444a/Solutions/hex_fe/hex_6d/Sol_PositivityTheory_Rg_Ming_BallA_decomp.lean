-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:40:14.342352+00:00
-- url     : https://prove2.me/submissions/d79b8bb9-b2d6-4b82-9dee-ed350ffcc733

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
import Theorems.hex_f5.hex_92.Thm_PositivityTheory_Rg_Ming_BallA_mem_ballM_self
import Theorems.hex_18.hex_52.Thm_PositivityTheory_Rg_Ming_BallA_ballM_eq_of_mem
import Theorems.hex_37.hex_a6.Thm_PositivityTheory_Rg_Ming_BallA_mem_symm
import Theorems.hex_c8.hex_70.Thm_PositivityTheory_Rg_Ming_BallA_isOpen_ballM
import Theorems.hex_81.hex_d3.Thm_PositivityTheory_Rg_Ming_BallA_isCompact_support
import Theorems.hex_17.hex_0d.Thm_PositivityTheory_Rg_Ming_BallA_uniform
import Theorems.hex_a9.hex_59.Thm_PositivityTheory_Rg_Ming_BallA_rep_mem
import Theorems.hex_a8.hex_70.Thm_PositivityTheory_Rg_Ming_BallA_rep_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.BallA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n r : ℕ}
variable {M : Type} [TopologicalSpace M]
namespace PositivityTheory.Rg.Ming.BallA
theorem _root_.solution (Ψ : SB (Matrix (Fin n) (Fin r) k)) :
    ∃ c₀ : kˣ, ∀ c : kˣ, valuation k (c : k) ≤ valuation k (c₀ : k) →
      ∃ S : Finset (Matrix (Fin n) (Fin r) k), (∀ x ∈ S, ∀ y ∈ ballM c x, Ψ.1 y = Ψ.1 x ∧ Ψ.1 x ≠ 0) ∧
        Ψ.1 = ∑ x ∈ S, Ψ.1 x • (ballM c x).indicator (fun _ => (1 : ℂ)) := by
  classical
  obtain ⟨c₀, hc₀⟩ := uniform Ψ
  refine ⟨c₀, fun c hc => ?_⟩
  have D := hc₀ c hc
  have hK := isCompact_support Ψ.2
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun y => ballM c y) (fun y => isOpen_ballM _ _)
    (fun z _ => Set.mem_iUnion.2 ⟨z, mem_ballM_self _ z⟩)

  have hS : ∀ x ∈ (T.filter fun y => Ψ.1 y ≠ 0).image (rep c), Ψ.1 x ≠ 0 ∧ rep c x = x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have hy0 := (Finset.mem_filter.1 hy).2
    exact ⟨by rw [D y hy0 _ (rep_mem c y)]; exact hy0, rep_eq (rep_mem c y)⟩
  refine ⟨(T.filter fun y => Ψ.1 y ≠ 0).image (rep c), fun x hx y hy => ?_, ?_⟩
  · exact ⟨D x (hS x hx).1 y hy, (hS x hx).1⟩
  · funext z
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hz : Ψ.1 z = 0
    · rw [hz]
      refine (Finset.sum_eq_zero fun x hx => ?_).symm
      have hzx : z ∉ ballM c x := fun hzx => (hS x hx).1 (by rw [← D x (hS x hx).1 z hzx]; exact hz)
      rw [Set.indicator_of_notMem hzx, mul_zero]
    · obtain ⟨y, hyT, hzy⟩ := Set.mem_iUnion₂.1 (hT hz)
      have hy0 : Ψ.1 y ≠ 0 := by rw [D z hz y (mem_symm hzy)]; exact hz
      have hmem : rep c y ∈ (T.filter fun y => Ψ.1 y ≠ 0).image (rep c) :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hyT, hy0⟩)
      have hz' : z ∈ ballM c (rep c y) := by rw [ballM_eq_of_mem (rep_mem c y)]; exact hzy
      rw [Finset.sum_eq_single (rep c y)]
      · rw [Set.indicator_of_mem hz', mul_one]
        exact D _ (hS _ hmem).1 z hz'
      · intro s hs hne
        have hzs : z ∉ ballM c s := by
          intro hzs
          apply hne
          rw [← (hS s hs).2, ← rep_eq hzs, rep_eq hzy]
        rw [Set.indicator_of_notMem hzs, mul_zero]
      · intro h; exact absurd hmem h
end PositivityTheory.Rg.Ming.BallA
