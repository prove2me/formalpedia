-- Prove2me | solution 1 for Formalism.L2.Col.clS_bd_of_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:45:13.101156+00:00
-- url     : https://prove2.me/submissions/5c1e22f1-129a-4283-aebf-2c5236e20600

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_e2.hex_ee.Thm_Formalism_L2_Col_clS_bd_int
import Theorems.hex_42.hex_9b.Thm_Formalism_L2_Col_clS_bd_sub
import Theorems.hex_3b.hex_0f.Thm_Formalism_L2_Col_clS_int_of_div
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {K : Type} [Field K] {n' n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq0 : (q : E) ≠ 0) {m B : ℕ} {v u : E} (hv : IntAt P ((q : E) ^ m * v)) (h : IntAt P ((v - u) / (q : E) ^ B)) :
    IntAt P ((q : E) ^ m * u) := by
  have e : u = v - (v - u) := by ring
  rw [e]
  exact clS_bd_sub hv (clS_bd_int _ (clS_int_of_div hq0 h))
end Formalism.L2.Col
