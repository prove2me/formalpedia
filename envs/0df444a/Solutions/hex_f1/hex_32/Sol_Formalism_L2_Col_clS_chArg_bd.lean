-- Prove2me | solution 1 for Formalism.L2.Col.clS_chArg_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:15:21.315604+00:00
-- url     : https://prove2.me/submissions/a121c66d-8c30-41d3-84e9-6ef6c3e3160c

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_5c.hex_6e.Thm_Formalism_L2_Col_clS_single_eN
import Theorems.hex_e2.hex_ee.Thm_Formalism_L2_Col_clS_bd_int
import Theorems.hex_1c.hex_26.Thm_Formalism_L2_Col_clS_bd_sum
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_61.hex_43.Thm_Formalism_L2_Col_ciIntAt_zero
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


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
theorem _root_.solution {m : ℕ} {x : HomE E (n' + (c + 1)) (n + c)} (hx : ∀ s l, IntAt P ((q : E) ^ m * x (Pi.single s 1) l)) :
    IntAt P ((q : E) ^ m * Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) x) := by
  unfold Loc.chArg
  refine clS_bd_sum _ _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have hs : n' + i + 1 < n' + (c + 1) := by omega
  rw [show Loc.eN E (n' + (c + 1)) (n' + i + 1) = Pi.single (⟨n' + i + 1, hs⟩ : Fin (n' + (c + 1))) 1 from
    (clS_single_eN (E := E) (⟨n' + i + 1, hs⟩ : Fin (n' + (c + 1)))).symm]
  unfold Loc.atN
  split_ifs
  · exact hx _ _
  · exact clS_bd_int _ ciIntAt_zero
end Formalism.L2.Col
