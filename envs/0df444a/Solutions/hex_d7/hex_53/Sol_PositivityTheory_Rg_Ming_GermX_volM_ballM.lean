-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.GermX.volM_ballM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:29:13.229978+00:00
-- url     : https://prove2.me/submissions/58f1e2a2-17cb-45b5-9e86-5f2b47b4eda2

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_fb.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MeasurableSetBallM
import Theorems.hex_68.hex_f7.Thm_PositivityTheory_Rg_Ming_GermX_vol_valSet
import Theorems.hex_f1.hex_ef.Thm_PositivityTheory_Rg_Ming_GermX_ballM_eq_pi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open scoped Topology Pointwise
noncomputable section
namespace PositivityTheory.Rg.Ming.GermX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem vol_valSet_lemma : SigmaCompactSpace k := by
  obtain ⟨t, ht0, ht1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation k)
  have hpos : (0 : ValueGroupWithZero k) < valuation k t := by
    rw [zero_lt_iff, ne_eq, map_eq_zero]
    exact ht0
  have hs : 1 < valuation k t⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ hpos).2 ht1
  refine SigmaCompactSpace.of_countable
    (Set.range fun n : ℕ => {x : k | valuation k x ≤ valuation k t⁻¹ ^ n}) (Set.countable_range _) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    exact IsNonarchimedeanLocalField.isCompact_closedBall k _
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := MulArchimedean.arch (valuation k x) hs
    exact Set.mem_sUnion.2 ⟨_, ⟨n, rfl⟩, hn⟩
variable {n r : ℕ}
end PositivityTheory.Rg.Ming.GermX
namespace PositivityTheory.Rg.Ming.GermX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end PositivityTheory.Rg.Ming.GermX
namespace PositivityTheory.Rg.Ming.GermX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
end PositivityTheory.Rg.Ming.GermX
namespace PositivityTheory.Rg.Ming
open PositivityTheory.Rg.Ming.GermX
end PositivityTheory.Rg.Ming
end
end

set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open scoped Topology Pointwise
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.GermX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n r : ℕ}
namespace PositivityTheory.Rg.Ming.GermX
theorem _root_.solution [MeasurableSpace k] [BorelSpace k] (ν : Measure k) (hν : IsUnitVol ν) (c : kˣ)
    (x₀ : Matrix (Fin n) (Fin r) k) :
    volM ν (Fin n) (Fin r) (ballM c x₀) = ∏ _i : Fin n, ∏ _l : Fin r, ENNReal.ofReal (nabs k c) := by
  haveI := hν.1
  haveI := vol_valSet_lemma (k := k)
  have h1 : (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin r => ν)
      (Set.univ.pi fun i => Set.univ.pi fun l => {y : k | valuation k (y - x₀ i l) ≤ valuation k (c : k)}) =
      ∏ _i : Fin n, ∏ _l : Fin r, ENNReal.ofReal (nabs k c) := by
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Measure.pi_pi]
    exact Finset.prod_congr rfl fun l _ => vol_valSet ν hν _ c
  rw [← h1, ballM_eq_pi]
  rfl
end PositivityTheory.Rg.Ming.GermX
