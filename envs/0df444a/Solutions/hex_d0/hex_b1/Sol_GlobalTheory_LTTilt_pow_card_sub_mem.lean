-- Prove2me | solution 1 for GlobalTheory.LTTilt.pow_card_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:21:08.233041+00:00
-- url     : https://prove2.me/submissions/a248e8a6-8633-4800-9e7d-46636e7da14f

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open GlobalTheory GlobalTheory.LTTilt
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism GlobalTheory.AinfK Formalism.BasicNotions.Examples₂.LB IsLocalRing
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTTilt
theorem _root_.solution (K : FinExt l) {π : ↥(OL K)} (hπ : Irreducible π) (c : ↥(OL K)) :
    intToOC K c ^ (l ^ fK K) - intToOC K c ∈ span {intToOC K π} := by
  have h := res_pow (card_res K) (residue _ c)
  rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff] at h
  obtain ⟨d, hd⟩ := GlobalTheory.AinfK.dvd_of_not_isUnit hπ h
  rw [Ideal.mem_span_singleton]
  exact ⟨intToOC K d, by rw [← map_pow, ← map_sub, hd, map_mul]⟩
end GlobalTheory.LTTilt
