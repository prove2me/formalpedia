-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.tb_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:37:37.561162+00:00
-- url     : https://prove2.me/submissions/ab2a6d6f-a4f9-4633-be65-821657165ad6

import Definitions.hex_3e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZmGAddI
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_c7.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealSpan
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (hI : IsSplit P I) (t t' : Fin (Module.finrank ℝ (IR I)) → ℝ) :
    tb hI (t + t') = tb hI t + tb hI t' := by
  simp only [tb, Pi.add_apply, add_smul, Finset.sum_add_distrib]
end ReciprocityTheory.ChartRestriction.G.I2.ZM
