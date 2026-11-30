-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.unitary_matrix_mem_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T14:29:46.256598+00:00
-- url     : https://prove2.me/submissions/e5ff853a-7258-4177-9559-462261da3f52

import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_31.hex_d9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SquareIntegrableInnerProduct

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
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) (y : Formalism.REAL.UJ ε) : Formalism.MainNotions.S.umat y ∈ UJset ε := y.2
end ReciprocityTheory.ChartRestriction.DS
