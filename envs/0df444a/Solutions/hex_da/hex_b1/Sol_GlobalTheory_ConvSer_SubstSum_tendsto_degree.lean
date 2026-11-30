-- Prove2me | solution 1 for GlobalTheory.ConvSer.SubstSum.tendsto_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:02:36.398524+00:00
-- url     : https://prove2.me/submissions/ad9803b7-3ffe-49a4-85e3-78522ae92715

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_4a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesConvergentSubstHasSumAndBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.SubstSum
variable {K : Type} [NormedField K] [IsUltrametricDist K] {τ : Type}
namespace GlobalTheory.ConvSer.SubstSum
theorem _root_.solution {σ : Type} [Fintype σ] :
    Filter.Tendsto (fun ν : σ →₀ ℕ => ν.degree) Filter.cofinite Filter.atTop := by
  classical
  rw [Filter.tendsto_atTop]
  intro b
  rw [Filter.eventually_cofinite]
  refine (Set.finite_Icc (0 : σ →₀ ℕ) (Finsupp.equivFunOnFinite.symm fun _ => b)).subset
    fun ν hν => ?_
  simp only [Set.mem_ofPred_eq, not_le] at hν
  refine Set.mem_Icc.2 ⟨zero_le, Finsupp.le_def.2 fun i => ?_⟩
  simpa using (Finsupp.le_degree i ν).trans hν.le
end GlobalTheory.ConvSer.SubstSum
