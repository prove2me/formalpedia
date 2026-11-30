-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.fockBasis_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:55:58.40832+00:00
-- url     : https://prove2.me/submissions/51eddc59-e554-476e-82ec-b240cb933491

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
theorem _root_.solution (S : Finset (Fin (n * n))) :
    fockBasis n S = ExteriorAlgebra.ιMulti ℂ S.card
      (fun i => Pi.single (finProdFinEquiv.symm (S.orderEmbOfFin rfl i)) (1 : ℂ)) := by
  have hb : fockBasis n S = ExteriorAlgebra.ιMulti ℂ S.card
      (((Pi.basisFun ℂ (Fin n × Fin n)).reindex finProdFinEquiv) ∘ S.orderEmbOfFin rfl) := by
    rw [fockBasis, ExteriorAlgebra.basis_apply]
    rfl
  have hv : ((Pi.basisFun ℂ (Fin n × Fin n)).reindex finProdFinEquiv) ∘ S.orderEmbOfFin rfl =
      fun i => Pi.single (finProdFinEquiv.symm (S.orderEmbOfFin rfl i)) (1 : ℂ) := by
    funext i
    simp
  rw [hb, hv]
end ReciprocityTheory.ChartRestriction.DS.TRGap
