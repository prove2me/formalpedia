-- Prove2me | solution 1 for GlobalTheory.MemLoc.ActLaws.extends_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:41:34.16621+00:00
-- url     : https://prove2.me/submissions/f47c0287-19c8-4611-b2e8-eb2116a5e966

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
import Theorems.hex_dd.hex_6a.Thm_P2M_GlobalTheory_MemLoc_ActLaws_awayMap_id__eefc1021a83a
import Theorems.hex_27.hex_12.Thm_GlobalTheory_MemLoc_ActLaws_acris_ext_pt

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
theorem _root_.solution {f : Per.Ainf l →+* Per.Ainf l} {F : Per.Acris l →+* Per.Acris l}
    (hf : GlobalTheory.CrisMaps.Extends f F) (e : ∀ x, f x = x) (x : Per.Acris l) : F x = x :=
  acris_ext_pt (RingHom.id _) F (RingHom.id _)
    (fun r => (hf.env r).trans (congrArg _ (Subtype.ext (awayMap_id₂ f e r))))
    (fun _ => rfl) x
end GlobalTheory.MemLoc.ActLaws
