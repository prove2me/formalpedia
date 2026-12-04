-- Prove2me | solution 1 for Formalism.L2.SG.LatBAsm.absNorm_Iq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:21:15.10334+00:00
-- url     : https://prove2.me/submissions/52e141fb-7abd-4537-ba97-c11701a3d6ad

import Definitions.hex_25.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerLatticeCoordinatesOf
import Definitions.hex_f6.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLat
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_dd.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FinrankLeOfMapLe
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_d3.hex_4b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateWords
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_ff.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LatBAsm
import Theorems.hex_4c.hex_be.Thm_Formalism_L2_SG_LatBAsm_absNorm_ddPow
import Theorems.hex_c7.hex_78.Thm_Formalism_L2_SG_LatBAsm_absNorm_qq
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf.StabIntSh Formalism.L2.SG.Pf.StabIntLat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LatBAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (w : Point D.host.E (D.R.rS + 1))
namespace Formalism.L2.SG.LatBAsm
theorem _root_.solution (q : Formalism.L2.SG.RealObj.FreeE w) :
    ((FractionalIdeal.absNorm (Iq w q) : ℚ) : ℝ) =
      (if selfP w q ∨ ¬ upperM w q then 1 else ((gS D : ℕ) : ℝ) ^ (2 * D.R.f)) *
        (D.host.rdE ^ (2 * D.R.f * hgt w q))⁻¹ := by
  unfold Iq
  split_ifs with h1
  · rw [absNorm_ddPow, one_mul]
  · rw [qdPow, map_mul, Rat.cast_mul, absNorm_qq, absNorm_ddPow]
end Formalism.L2.SG.LatBAsm
