-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.isSmoothL2_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:02:15.445518+00:00
-- url     : https://prove2.me/submissions/5a1bacc3-1b9a-479d-8dea-11621a160643

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_52.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiExistsOfFormula
import Definitions.hex_ca.hex_e9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Resolvent
import Definitions.hex_17.hex_d7.Def_Formalism_FormalDegreeBessel_StatementIO
import Definitions.hex_10.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Gelfand
import Definitions.hex_60.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_AntiEIsGlRep
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_5b.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumA
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Theorems.hex_31.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_icx_eword_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {F G : Matrix (Fin n) (Fin n) ℂ → ℂ} (hF : IsSmoothL2 ε F)
    (h : ∀ g, inUJ ε g → F g = G g) : IsSmoothL2 ε G := by
  unfold IsSmoothL2 Formalism.REAL.SmoothOnG at hF ⊢
  refine ⟨fun g₀ hg₀ => ?_, fun w => ?_⟩
  · obtain ⟨U, F', hU, hg, hF', hE⟩ := hF.1 g₀ hg₀
    exact ⟨U, F', hU, hg, hF', fun g hgU hgJ => by rw [← h g hgJ]; exact hE g hgU hgJ⟩
  · have e : (fun y : Formalism.REAL.UJ ε => Formalism.REAL.Eword ε w G (Formalism.MainNotions.S.umat y)) =
        fun y => Formalism.REAL.Eword ε w F (Formalism.MainNotions.S.umat y) :=
      funext fun y => (icx_eword_congr h w (Formalism.MainNotions.S.umat y) y.2).symm
    rw [e]
    exact hF.2 w
end ReciprocityTheory.ChartRestriction.DS
