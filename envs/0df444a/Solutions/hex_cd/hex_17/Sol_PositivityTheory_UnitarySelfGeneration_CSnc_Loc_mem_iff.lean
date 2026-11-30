-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.CSnc.Loc.mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:33:46.168904+00:00
-- url     : https://prove2.me/submissions/7c094f29-e202-4784-84c7-57e19b0e8db0

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_b3.hex_a9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SmoothContinuousAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.CSnc
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology Set Asymptotics HolomorphicMinorCharts
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ} {n : ℕ} {W : Fin n → Set X}
namespace PositivityTheory.UnitarySelfGeneration.CSnc
namespace Loc
theorem _root_.solution {x : X} {ψ : OpenPartialHomeomorph X (Fin e → ℂ)} {σ : Fin n → Option (Fin e)} {mm : Fin e → ℕ}
    (h : Loc A L s W x ψ σ mm) {y : X} (hy : y ∈ ψ.source) (k : Fin n) :
    y ∈ W k ↔ ∃ i, σ k = some i ∧ ψ y i = 0 := by
  constructor
  · intro h1
    have : y ∈ W k ∩ ψ.source := ⟨h1, hy⟩
    rw [h.2.2.2.2.1] at this
    exact this.2
  · intro h1
    have : y ∈ W k ∩ ψ.source := by rw [h.2.2.2.2.1]; exact ⟨hy, h1⟩
    exact this.1
end Loc
end PositivityTheory.UnitarySelfGeneration.CSnc
