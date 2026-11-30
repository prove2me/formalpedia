-- Prove2me | solution 1 for Formalism.L2.SG.LocVolKap.locF_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:08:12.964506+00:00
-- url     : https://prove2.me/submissions/893f3211-c6d9-4acd-819e-67a7fccb45e2

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
import Theorems.hex_ea.hex_47.Thm_Formalism_L2_SG_LocVolKap_sc_one
import Theorems.hex_98.hex_52.Thm_Formalism_L2_SG_LocVolKap_alp_last

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVolKap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism.BasicNotions
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.LocVolKap
theorem _root_.solution {v : PlX X} {r : ℕ} (Y : TupV (E := X.B.I.E) v X.B.I.n (r + 1)) :
    locF v Y (Fin.last r) = Y (Fin.last r) := by
  rw [locF, alp_last, sc_one, one_smul]
end Formalism.L2.SG.LocVolKap
