-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.third_bound_of_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:04:01.006142+00:00
-- url     : https://prove2.me/submissions/37cfe20a-802c-4b18-9f8b-39608a254d4a

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_65.hex_29.Thm_Formalism_MainNotions_BridgeLemma_third_part_of_estimates
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (c₁ A₁ : ℝ) (hc₁ : 0 < c₁) (hA₁ : 0 ≤ A₁) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ n₁ : ℕ, ∀ Cb : ℝ, ∃ C₁ : ℝ, ∀ (D : Formalism.BasicNotions.D7) (Cres : ℝ) (n₀ : ℕ) (A C cb : ℝ),
      n₁ ≤ n₀ → C₁ ≤ C →
      ((ArchimedeanSignatureMatching D ∧ adm5 D ∧ adm6 D ∧ adm7 D Cres ∧ adm8 D) → DiscreteSeriesDecayBound D → Conclusion2 D n₀ A Cb →
        StepsC n₀ A C cb c₁ A₁) →
      TowerRallisLemma D Cres n₀ A Cb C c' cb := by
  obtain ⟨c', hc', n₁, h⟩ := third_part_of_estimates c₁ A₁ hc₁ hA₁
  refine ⟨c', hc', n₁, fun Cb => ?_⟩
  obtain ⟨C₁, h⟩ := h Cb
  exact ⟨C₁, fun D Cres n₀ A C cb hn hC hS hadm hdec hb => h D n₀ A C cb hn hC hb (hS hadm hdec hb)⟩
end Formalism.MainNotions.BridgeLemma
