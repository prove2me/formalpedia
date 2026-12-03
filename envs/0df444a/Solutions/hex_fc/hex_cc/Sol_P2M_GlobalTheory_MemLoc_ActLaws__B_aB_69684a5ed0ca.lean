-- Prove2me | solution 1 for P2M_GlobalTheory_MemLoc_ActLaws__B_aB_69684a5ed0ca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:33:03.257162+00:00
-- url     : https://prove2.me/submissions/265e07cd-fee9-4cf1-9509-01838d647246

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
import Theorems.hex_90.hex_38.Thm_GlobalTheory_CrisMaps_phiA_extends
import Theorems.hex_db.hex_fc.Thm_GlobalTheory_RingIface_aB_eq_alg
import Theorems.hex_fe.hex_60.Thm_P2M_GlobalTheory_CrisMaps__B_phiA_df6bd559ca39


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ActLaws
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.ActLaws
theorem _root_.solution (a : Per.Ainf l) : Per.φB l (Per.aB l a) = Per.aB l (Per.φA l a) := by
  rw [GlobalTheory.RingIface.aB_eq_alg, GlobalTheory.RingIface.aB_eq_alg, GlobalTheory.CrisMaps.φB_phiA, (GlobalTheory.CrisMaps.phiA_extends l).alg]
end GlobalTheory.MemLoc.ActLaws
