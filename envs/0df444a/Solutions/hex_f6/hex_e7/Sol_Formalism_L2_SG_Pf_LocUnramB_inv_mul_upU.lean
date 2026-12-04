-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramB.inv_mul_upU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:21:23.564642+00:00
-- url     : https://prove2.me/submissions/80e56206-f7ff-42ce-b2d7-4542a0860105

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Theorems.hex_2a.hex_48.Thm_Formalism_L2_SG_Pf_LocUnramB_det_upU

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
theorem _root_.solution {A : Matrix (Fin n) (Fin n) B} (h : IsUpU A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul _ (by rw [det_upU h]; exact isUnit_one)
end Formalism.L2.SG.Pf.LocUnramB
