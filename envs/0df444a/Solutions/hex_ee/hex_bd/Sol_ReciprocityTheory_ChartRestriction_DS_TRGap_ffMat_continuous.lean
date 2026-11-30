-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.ffMat_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:08:06.65964+00:00
-- url     : https://prove2.me/submissions/0693c5bb-1e6e-47fc-a880-995bd4dcb3e6

import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Definitions.hex_cd.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysDiagSingle
import Theorems.hex_cb.hex_ce.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ffMat_poly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (S T : Finset (Fin (n * n))) :
    Continuous fun k : Matrix (Fin n) (Fin n) ℂ => ffMat ε k S T := by
  obtain ⟨P, hP⟩ := ffMat_poly (ε := ε) S T
  simp only [hP]
  refine (MvPolynomial.continuous_eval P).comp ?_
  refine continuous_pi fun p => ?_
  rcases p with p | p
  · exact (continuous_apply p.2).comp (continuous_apply p.1)
  · exact continuous_star.comp ((continuous_apply p.2).comp (continuous_apply p.1))
end ReciprocityTheory.ChartRestriction.DS.TRGap
