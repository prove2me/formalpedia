-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.adPhys_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:16:22.66817+00:00
-- url     : https://prove2.me/submissions/ae18d97a-4fd5-4bef-97da-c36d47d6f161

import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Definitions.hex_cd.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysDiagSingle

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
theorem _root_.solution (k : Matrix (Fin n) (Fin n) ℂ) (y : Fin n × Fin n) :
    adPhys ε k (Pi.single y 1) = ∑ x, adMat ε k x y • Pi.single x (1 : ℂ) := by
  funext z
  simp [adPhys, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
end ReciprocityTheory.ChartRestriction.DS.TRGap
