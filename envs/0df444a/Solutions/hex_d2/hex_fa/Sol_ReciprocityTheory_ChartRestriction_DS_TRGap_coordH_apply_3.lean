-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.DS.TRGap.coordH_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:43:00.62798+00:00
-- url     : https://prove2.me/submissions/37f79133-ef59-4a66-abb8-b29cfebae76e

import Definitions.hex_ec.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_FfExpWedgeHasDeriv
import Definitions.hex_9e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysApplySingle
import Definitions.hex_94.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Bridge
import Definitions.hex_68.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HasDerivAtRealOfComplex
import Definitions.hex_e0.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ActDiagMemOfWK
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
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
theorem solution (y : TensorProduct ℂ D (Fock n)) (s : Finset (Fin (n * n))) :
    coordH y s = ((tcoef ((fockBasis n).coord s) y : D) : H) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
