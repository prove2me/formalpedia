-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.SmDerA.smulI_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T14:19:22.902076+00:00
-- url     : https://prove2.me/submissions/b0db4c21-2e60-4f5c-b0ea-ab8ef2010922

import Definitions.hex_dd.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDS
import Definitions.hex_67.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothBr
import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.SmDerA
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] (E : Fin n → Fin n → Module.End ℂ M)
namespace ReciprocityTheory.ChartRestriction.DS.SmDerA
theorem _root_.solution (u : Module.End ℂ M) : (Complex.I • u) * (Complex.I • u) = -(u * u) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
end ReciprocityTheory.ChartRestriction.DS.SmDerA
