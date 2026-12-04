-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupGlob.isUpUni_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:12:00.665584+00:00
-- url     : https://prove2.me/submissions/877ff7f6-8b24-4899-a28e-c93238db58fc

import Definitions.hex_02.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CornerConj
import Definitions.hex_bc.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GlobMoveOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlob
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D)
variable {Zd}
namespace Formalism.L2.SG.Pf.TupGlob
theorem _root_.solution {K : Type*} [CommRing K] {n : ℕ} {U : Matrix (Fin n) (Fin n) K} (h : IsUp U) : IsUpUni U :=
  fun i j => ⟨fun hji => h.2 j i hji, by rintro rfl; exact h.1 i⟩
end Formalism.L2.SG.Pf.TupGlob
