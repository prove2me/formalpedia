-- Prove2me | Theorems.hex_42.hex_16.Thm_GlobalTheory_SgInf_RegInv_herm_inv
-- name    : GlobalTheory.SgInf.RegInv.herm_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:52:34.473474+00:00
-- url     : https://prove2.me/theorems/421681c2-f462-5068-8ddd-ddb38da11c37
-- title:
--   Reg Inv: herm inv
-- statement:
--   The Reg Inv construction uses the herm inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselZhatInvAndRegularIff.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselZhatInvAndRegularIff.lean#L32-L37

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_61.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselZhatInvAndRegularIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.RegInv

theorem GlobalTheory.SgInf.RegInv.herm_inv {k r : ℕ} {γ : Mat k r} (h : γ ∈ GG k r) (v w : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) (γ⁻¹ *ᵥ v) w = star (herm (Hpk k r) (γ *ᵥ w) v) := by sorry
