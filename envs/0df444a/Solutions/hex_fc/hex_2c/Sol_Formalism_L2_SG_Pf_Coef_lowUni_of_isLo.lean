-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.lowUni_of_isLo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:02:39.473754+00:00
-- url     : https://prove2.me/submissions/bc32ced2-a5fc-4136-aa4e-9b941fda1aeb

import Definitions.hex_28.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhase
import Definitions.hex_58.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPh
import Definitions.hex_03.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOrb
import Definitions.hex_cc.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhaseL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [CommRing K] {n : ℕ}
namespace Formalism.L2.SG.Pf.Coef
theorem _root_.solution {A : Matrix (Fin n) (Fin n) K} (h : IsLo A) : Formalism.DoubleCosetMeasures.IsLowUni A :=
  ⟨fun i j hij => h.2 i j hij, h.1⟩
end Formalism.L2.SG.Pf.Coef
