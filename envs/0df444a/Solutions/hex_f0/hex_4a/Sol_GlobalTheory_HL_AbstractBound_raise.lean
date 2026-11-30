-- Prove2me | solution 1 for GlobalTheory.HL.AbstractBound.raise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:41:20.86913+00:00
-- url     : https://prove2.me/submissions/c8efd215-dd97-4281-acdc-294f92942431

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermExponentsNonnegAndDefectGroupBound
import Definitions.hex_ed.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonzeroDefectHeightPowerAbsorbsConstants
import Definitions.hex_51.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Equality
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmpSqLeHeightMulMass
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalSumsEqConstMulCoordinateSumsStatement
import Definitions.hex_e1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesLocalHeightEqResidueCardStatement
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetAmplitudeBoundLocal
import Theorems.hex_5f.hex_22.Thm_GlobalTheory_HL_AbstractBound_nn_eq_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_14.hex_f1.Thm_GlobalTheory_HL_Defect_exponents_and_defect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.AbstractBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)
namespace GlobalTheory.HL.AbstractBound
theorem _root_.solution [IsNonarchimedeanLocalField F] [CharZero F] {C : ℝ} (hC : 39 ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (S.Hp ^ (39 * (r + 1) ^ 2) * t) * S.nn ≤
      ENNReal.ofReal (S.Hp ^ (C * ((r : ℝ) + 1) ^ 2) * t) * S.nn := by
  by_cases h : ∃ d Λ, S.IsTerm d Λ
  · obtain ⟨d, Λ, hd⟩ := h
    have h1 : 1 ≤ S.Hp := (GlobalTheory.HL.Defect.exponents_and_defect L r k S d Λ hd).2.2.2.2.1
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ht)) _
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le h1 ?_
    push_cast
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  · push_neg at h
    simp [nn_eq_zero S h]
end GlobalTheory.HL.AbstractBound
