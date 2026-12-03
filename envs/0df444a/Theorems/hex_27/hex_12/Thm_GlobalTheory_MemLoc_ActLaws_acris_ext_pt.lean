-- Prove2me | Theorems.hex_27.hex_12.Thm_GlobalTheory_MemLoc_ActLaws_acris_ext_pt
-- name    : GlobalTheory.MemLoc.ActLaws.acris_ext_pt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:32:02.376267+00:00
-- url     : https://prove2.me/theorems/271202a0-1482-5d44-b608-1650d5bf0b04
-- title:
--   Act Laws: acris ext pt
-- statement:
--   The Act Laws construction uses the acris ext pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRingsGaloisActionLawsFrobeniusComm.lean#L116-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRingsGaloisActionLawsFrobeniusComm.lean#L116-L122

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

theorem GlobalTheory.MemLoc.ActLaws.acris_ext_pt (f : Per.Acris0 l →+* Per.Acris0 l) (φ ψ : Per.Acris l →+* Per.Acris l)
    (hφ : ∀ r, φ (algebraMap (Per.Acris0 l) (Per.Acris l) r) = algebraMap (Per.Acris0 l) (Per.Acris l) (f r))
    (hψ : ∀ r, ψ (algebraMap (Per.Acris0 l) (Per.Acris l) r) = algebraMap (Per.Acris0 l) (Per.Acris l) (f r))
    (x : Per.Acris l) : φ x = ψ x := by sorry
