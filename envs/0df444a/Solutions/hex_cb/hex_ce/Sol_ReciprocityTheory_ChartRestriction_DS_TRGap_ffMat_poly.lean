-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.ffMat_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:57:08.036122+00:00
-- url     : https://prove2.me/submissions/d99e1de8-42a2-4a1e-be81-b6c19bb183d9

import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Definitions.hex_cd.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysDiagSingle
import Theorems.hex_6f.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_eval_adPoly
import Theorems.hex_02.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ffMat_eq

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
    ∃ P : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ, ∀ k : Matrix (Fin n) (Fin n) ℂ,
      ffMat ε k S T = MvPolynomial.eval (Sum.elim (fun p => k p.1 p.2) (fun p => star (k p.1 p.2))) P := by
  refine ⟨∑ h : Fin T.card → Fin n × Fin n,
    (∏ i, adPoly ε (h i) (finProdFinEquiv.symm (T.orderEmbOfFin rfl i))) *
      MvPolynomial.C ((fockBasis n).repr (ExteriorAlgebra.ιMulti ℂ T.card (fun i => Pi.single (h i) (1 : ℂ))) S),
    fun k => ?_⟩
  rw [ffMat_eq, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_mul, map_prod, MvPolynomial.eval_C]
  simp only [eval_adPoly]
end ReciprocityTheory.ChartRestriction.DS.TRGap
