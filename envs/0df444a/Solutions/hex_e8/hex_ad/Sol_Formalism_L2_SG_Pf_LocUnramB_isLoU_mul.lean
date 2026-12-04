-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramB.isLoU_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:02:07.837812+00:00
-- url     : https://prove2.me/submissions/54193749-4496-4754-965a-dff050a62a43

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Theorems.hex_f8.hex_42.Thm_Formalism_L2_SG_Pf_LocUnramB_isLowUni_of
import Theorems.hex_8f.hex_76.Thm_Formalism_L2_SG_Pf_LocUnramB_isLoU_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramB
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory
open Classical
variable {B : Type} [CommRing B] (R : Subring B) {n : ℕ}
namespace Formalism.L2.SG.Pf.LocUnramB
theorem _root_.solution {A A' : Matrix (Fin n) (Fin n) B} (h : IsLoU A) (h' : IsLoU A') : IsLoU (A * A') :=
  isLoU_of (Formalism.DoubleCosetMeasures.isLowUni_mul B (isLowUni_of h) (isLowUni_of h'))
end Formalism.L2.SG.Pf.LocUnramB
