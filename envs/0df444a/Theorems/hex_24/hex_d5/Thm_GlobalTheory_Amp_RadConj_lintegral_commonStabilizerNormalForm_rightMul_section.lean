-- Prove2me | Theorems.hex_24.hex_d5.Thm_GlobalTheory_Amp_RadConj_lintegral_commonStabilizerNormalForm_rightMul_section
-- name    : GlobalTheory.Amp.RadConj.lintegral_commonStabilizerNormalForm_rightMul_section
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:18:40.020315+00:00
-- url     : https://prove2.me/theorems/24d56a21-04ab-596b-8bce-fa4029577d2a
-- title:
--   Rad Conj: lintegral common Stabilizer Normal Form right Mul section
-- statement:
--   The Rad Conj construction uses the lintegral common Stabilizer Normal Form right Mul section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralFlagUnipotentEqStabilizerTimesSection.lean#L353-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralFlagUnipotentEqStabilizerTimesSection.lean#L353-L367

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_4e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralRadicalEqTopSectionSplitStatement
import Definitions.hex_49.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFlagUnipotentEqStabilizerTimesSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RadConj

theorem GlobalTheory.Amp.RadConj.lintegral_commonStabilizerNormalForm_rightMul_section (k r j : ℕ) (β : Fin r → ℕ) (f : Mt k r → ℝ≥0∞) (hf : Measurable f)
    (q : PSec k r j × (UToff β → ℂ)) : ∫⁻ ρ, f (rmulM (sEl k r j β q) ρ) ∂(lebR0 k r j β) =
      ∫⁻ x : UTin β → ℂ, ∫⁻ p : PTop k r j,
        f (Matrix.of.symm (uEmb k r (upperIn β x) * (pTop k r j p * pSec k r j q.1) * uEmb k r (upperOff β q.2))) := by sorry
