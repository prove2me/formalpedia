-- Prove2me | solution 1 for Formalism.L2.SG.KappaOffDiagonal.pairsDegCutC_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:31:29.463256+00:00
-- url     : https://prove2.me/submissions/e8aa789e-30d8-40b8-b856-891d93ed0aee

import Mathlib
import Definitions.hex_84.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanTermANonneg
import Definitions.hex_10.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanCosetSumLe
import Definitions.hex_73.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ExpQuarterMulExpQuarterLeTwo
import Definitions.hex_3a.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PairsDegCutCOfSteps
import Theorems.hex_f3.hex_78.Thm_Formalism_L2_SG_KappaOffDiagonal_PgLe_pgLeC_of
import Theorems.hex_ff.hex_44.Thm_Formalism_L2_SG_KappaOffDiagonal_cosetsC_holds
import Theorems.hex_76.hex_6e.Thm_Formalism_L2_SG_KappaOffDiagonal_pairsDegCutC_of_cut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KappaOffDiagonal
namespace Formalism.L2.SG.KappaOffDiagonal
theorem _root_.solution (hFold : FoldOKC) (hFE : FundExistsC) (hOI : OOIntAllC)
    (hIV : IrrVecC) (hJP : JPosC) (hTy : TypeC) (hDl : DelC) (hDim : DimFormC)
    (hS : Formalism.L2.SG.Pf.SatGramLoc.SplitPrimeLoc) (hRC : Formalism.L2.SG.Pf.SatGramLoc.RedCore) :
    Formalism.L2.SG.RowsConc.PairsDegCutC :=
  pairsDegCutC_of_cut hFold hFE hOI hIV hJP hTy hDl cosetsC_holds hDim (PgLe.pgLeC_of hS hRC)
end Formalism.L2.SG.KappaOffDiagonal
