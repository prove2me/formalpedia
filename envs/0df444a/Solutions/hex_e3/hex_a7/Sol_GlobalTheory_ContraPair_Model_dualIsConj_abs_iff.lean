-- Prove2me | solution 1 for GlobalTheory.ContraPair.Model.dualIsConj_abs_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:25:00.099475+00:00
-- url     : https://prove2.me/submissions/7f0fa33b-48bc-4905-8e5f-cd21204c4fa9

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
import Theorems.hex_9d.hex_6d.Thm_GlobalTheory_ContraPair_Model_dualIsConj_line_iff
import Theorems.hex_80.hex_a6.Thm_GlobalTheory_CuspRep_Model_isCsd_absC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open GlobalTheory GlobalTheory.ContraPair GlobalTheory.ContraPair.Model
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}
theorem solution (s : ℂ) : DualIsConj (line le_rfl (CuspRep.Model.absC L s)) ↔ s = 0 := by
  rw [dualIsConj_line_iff]
  exact CuspRep.Model.isCsd_absC s
