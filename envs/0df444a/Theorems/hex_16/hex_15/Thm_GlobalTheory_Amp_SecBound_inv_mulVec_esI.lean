-- Prove2me | Theorems.hex_16.hex_15.Thm_GlobalTheory_Amp_SecBound_inv_mulVec_esI
-- name    : GlobalTheory.Amp.SecBound.inv_mulVec_esI
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:56:06.461587+00:00
-- url     : https://prove2.me/theorems/1615f11f-2c0b-5c47-b38c-57b9164cffe0
-- title:
--   Sec Bound: inv mul Vec es I
-- statement:
--   The Sec Bound construction uses the inv mul Vec es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelHeightBoundSection.lean#L270-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelHeightBoundSection.lean#L270-L285

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_ff.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedDualVectorPairingBoundedMajorantStatement
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_dd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelHeightBoundSection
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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.SecBound
variable {k r : ℕ}

theorem GlobalTheory.Amp.SecBound.inv_mulVec_esI (B : Fin r → Fin (k + 1) → ℂ) {S u : Matrix (Fin r) (Fin r) ℂ} (hS : Sᴴ = -S)
    (hu : IsUnit u.det) (b : Fin r) :
    (pEl k r B S * uEmb k r u)⁻¹ *ᵥ bvec (esI k r b) =
      yVec k r (fun a => star (u b a)) + midVec k r (-B b) +
        xVec k r (u⁻¹ *ᵥ fun a => -S a b - herm (Hb k) (B b) (B a) / 2) := by sorry
