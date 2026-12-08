-- Prove2me | solution 3 for GlobalTheory.ParAtCompare.datAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:45:10.264151+00:00
-- url     : https://prove2.me/submissions/9aaf9310-21aa-40d0-aa42-423594becac0

import Mathlib
import Definitions.hex_84.hex_a8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreAt
import Definitions.hex_5f.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfLevelCoefficients
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalfOfPrimesIffLevelPb
import Theorems.hex_9d.hex_a9.Thm_Formalism_L2_Pj_datHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ParAtCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke
theorem solution (D : D7) : HalfLevelCoefficients.datAt D = datumAtLift D _ (datHolds D) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold HalfLevelCoefficients.datAt; try unfold datumAtLift; try unfold datHolds; first | rfl | ring | abel | norm_num | simp_all | grind)
