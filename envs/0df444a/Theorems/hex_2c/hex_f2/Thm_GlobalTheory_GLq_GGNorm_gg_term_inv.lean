-- Prove2me | Theorems.hex_2c.hex_f2.Thm_GlobalTheory_GLq_GGNorm_gg_term_inv
-- name    : GlobalTheory.GLq.GGNorm.gg_term_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:38:59.72115+00:00
-- url     : https://prove2.me/theorems/2cf269f1-9733-560d-8fb6-139886a96dc8
-- title:
--   GGNorm: gg term inv
-- statement:
--   The GGNorm construction uses the gg term inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GelfandGraevCharacterGLnNormAndReciprocity.lean#L30-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GelfandGraevCharacterGLnNormAndReciprocity.lean#L30-L45

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_0c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockDiagonalWithIdentityGLEqOneIff
import Definitions.hex_ef.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerDatumAndHalfLevels
import Definitions.hex_52.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GelfandGraevCharacterGLnNormAndReciprocity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GGNorm
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.GGNorm.gg_term_inv (ψ : AddChar (ZMod g) ℂ) {n : ℕ} (u : Gn g n) :
    (if IsUniUp ((u⁻¹ : Gn g n) : Mt g n) then
        ψ (∑ i ∈ Finset.range (n - 1), entN ((u⁻¹ : Gn g n) : Mt g n) i (i + 1)) else 0) =
      if IsUniUp (u : Mt g n) then (ψ (∑ i ∈ Finset.range (n - 1), entN (u : Mt g n) i (i + 1)))⁻¹ else 0 := by sorry
