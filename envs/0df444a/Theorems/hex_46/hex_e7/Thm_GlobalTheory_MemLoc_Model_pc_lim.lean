-- Prove2me | Theorems.hex_46.hex_e7.Thm_GlobalTheory_MemLoc_Model_pc_lim
-- name    : GlobalTheory.MemLoc.Model.pc_lim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:05:21.602691+00:00
-- url     : https://prove2.me/theorems/46e7e549-385b-5e0f-b55a-6756d009ff07
-- title:
--   Model: pc lim
-- statement:
--   The Model construction uses the pc lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsLogAExtends.lean#L124-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsLogAExtends.lean#L124-L145

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_16.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonicalAcrisToBdRPlusUniqueEquivariantApproxStatement
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.Model
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.MemLoc.Model.pc_lim (R : Type) [CommRing R] (s : ℕ → R)
    (hs : ∀ r n, l ^ r ≤ n → ∃ z : R, s n - s (l ^ r) = (l : R) ^ r * z) :
    ∃ y : GlobalTheory.AdicMaps.PHat l R, ∀ r n, l ^ r ≤ n →
      ∃ z : GlobalTheory.AdicMaps.PHat l R, y - algebraMap R _ (s n) = ((l : ℕ) : GlobalTheory.AdicMaps.PHat l R) ^ r * z := by sorry
