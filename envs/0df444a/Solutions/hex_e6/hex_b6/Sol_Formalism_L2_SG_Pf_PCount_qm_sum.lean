-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.qm_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:07:45.953788+00:00
-- url     : https://prove2.me/submissions/b1b6b7bc-a8b3-4815-830c-c8080417b66e

import Definitions.hex_79.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZzPlusSecondProjection
import Definitions.hex_af.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefLoc
import Definitions.hex_31.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGCong
import Definitions.hex_4e.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefXiTyped
import Theorems.hex_02.hex_ea.Thm_Formalism_L2_SG_Pf_PCount_qm_zero
import Theorems.hex_21.hex_9b.Thm_Formalism_L2_SG_Pf_PCount_qm_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] [ValuativeRel K] (q : K)
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, QM q (f i)) : QM q (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (QM q) (fun _ _ => qm_add q) (qm_zero q) h
end Formalism.L2.SG.Pf.PCount
