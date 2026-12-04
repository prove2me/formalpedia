-- Prove2me | Theorems.hex_16.hex_07.Thm_GlobalTheory_LogU_isLogJ_extends
-- name    : GlobalTheory.LogU.isLogJ_extends
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:15.665818+00:00
-- url     : https://prove2.me/theorems/16078ca0-02c0-5fbf-b322-0c0b4e8a54b9
-- title:
--   Log U: is Log J extends
-- statement:
--   The Log U construction uses the is Log J extends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisEqZeroOfForallDvd.lean#L54-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisEqZeroOfForallDvd.lean#L54-L66

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_b1.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusAcrisDecompositionMuPower
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisEqZeroOfForallDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.LogU
open GlobalTheory.MemLoc
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LogU.isLogJ_extends {f : Per.Ainf l →+* Per.Ainf l} {F : Per.Acris l →+* Per.Acris l}
    (hf : GlobalTheory.CrisMaps.Extends f F) {w : Per.Ainf l} {y : Per.Acris l}
    (hy : IsLogJ w y) : IsLogJ (f w) (F y) := by sorry
