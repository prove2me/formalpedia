-- Prove2me | Theorems.hex_1d.hex_c9.Thm_GlobalTheory_Hk3_GramSep_ringHomConjTranspose_mul_rev
-- name    : GlobalTheory.Hk3.GramSep.ringHomConjTranspose_mul_rev
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:28:05.657166+00:00
-- url     : https://prove2.me/theorems/1dc9e1e8-e8f7-53ba-a6c7-3ced1820595a
-- title:
--   Gram Sep: ring Hom Conj Transpose mul rev
-- statement:
--   The Gram Sep construction uses the ring Hom Conj Transpose mul rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralGramCorrectionSkewHermitianMaximal.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralGramCorrectionSkewHermitianMaximal.lean#L13-L16

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_6f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGramCorrectionSkewHermitianMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.GramSep
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.GramSep.ringHomConjTranspose_mul_rev (σ : L →+* L) {a b c : ℕ} (A : Matrix (Fin a) (Fin b) L) (B : Matrix (Fin b) (Fin c) L) :
    Formalism.UG.cT σ (A * B) = Formalism.UG.cT σ B * Formalism.UG.cT σ A := by sorry
