-- Prove2me | solution 1 for P2M_GlobalTheory_CrisMaps__B_phiA_df6bd559ca39
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:45:45.344936+00:00
-- url     : https://prove2.me/submissions/ae80b94b-0f7a-4ea8-81ff-2403a272f1a0

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Theorems.hex_b1.hex_f2.Thm_GlobalTheory_CrisMaps_phiA_eq
import Theorems.hex_84.hex_53.Thm_P2M_FrobeniusPeriodAlgebraMap_Bridge_CrisMaps__B_algebraMap_faca082fbfc9
import Theorems.hex_ff.hex_21.Thm_P2M_GlobalTheory_CrisMaps__B_algebraMap_317f7131d843


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CrisMaps
open Formalism GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CrisMaps
theorem _root_.solution (l : ℕ) [Fact l.Prime] (x : Per.Acris l) :
    Per.φB l (algebraMap (Per.Acris l) (Per.Bcris l) x) = algebraMap (Per.Acris l) (Per.Bcris l) (phiA l x) := by
  rw [phiA_eq]; exact φB_algebraMap l x
end GlobalTheory.CrisMaps
