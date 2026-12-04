-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.DualityBasisChange.frameBasisL_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:16:56.729341+00:00
-- url     : https://prove2.me/submissions/613774d9-734c-4e61-a579-cf69fe820934

import Mathlib
import Definitions.hex_d5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocGlobInt
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_5f.hex_01.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CntNotInt
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_66.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensFrame
import Theorems.hex_11.hex_00.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_span_locFam
import Theorems.hex_dd.hex_e8.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_linIndep_of_gram_unit
import Theorems.hex_1c.hex_31.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_gaPlus_det_unit
import Theorems.hex_44.hex_a6.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_ga_det_ne
import Theorems.hex_ec.hex_5d.Thm_Formalism_L2_SG_CntLocal_gaPlus_eq_gram
import Theorems.hex_4a.hex_8f.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_gaPlus_eq_gram
import Theorems.hex_40.hex_e9.Thm_Formalism_L2_SG_Pf_Cnt_PairSpanDimension_totPos_ne_zero
import Theorems.hex_f3.hex_c4.Thm_Formalism_L2_SG_Pf_Cnt_perpendicular_definition_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp}
namespace Formalism.L2.SG.Pf.Cnt.DualityBasisChange
theorem _root_.solution : FrameBasisL := by
  intro D δ M hA L u u' hT F0 what₂ hR F' hz hP p
  refine ⟨?_, span_locFam hA L p F0 F'⟩
  have hG : Gflag F0 F'.fl ≠ 0 := PairSpanDimension.totPos_ne_zero hP
  obtain ⟨hC, -, -, -⟩ := perpendicular_definition_holds D u u' hT F0 what₂ hR _ F' hz rfl hP
  apply linIndep_of_gram_unit (L.H p)
  rw [← gaPlus_eq_gram L δ p F0 F']
  exact gaPlus_det_unit hA p _ _ _ (ga_det_ne F0 F' hG hC)
end Formalism.L2.SG.Pf.Cnt.DualityBasisChange
