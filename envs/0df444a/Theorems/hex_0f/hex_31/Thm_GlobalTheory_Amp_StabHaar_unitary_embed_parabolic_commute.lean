-- Prove2me | Theorems.hex_0f.hex_31.Thm_GlobalTheory_Amp_StabHaar_unitary_embed_parabolic_commute
-- name    : GlobalTheory.Amp.StabHaar.unitary_embed_parabolic_commute
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:18:56.049808+00:00
-- url     : https://prove2.me/theorems/0f3134b4-4a00-531f-af2e-e16cb111783a
-- title:
--   Stab Haar: unitary embed parabolic commute
-- statement:
--   The Stab Haar construction uses the unitary embed parabolic commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerHaarUnimodularNormal.lean#L135-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerHaarUnimodularNormal.lean#L135-L154

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
variable {k : ℕ}

theorem GlobalTheory.Amp.StabHaar.unitary_embed_parabolic_commute (v : Matrix (Fin r) (Fin r) ℂ) (B B' : Fin r → Fin (k + 1) → ℂ) (S S' : Matrix (Fin r) (Fin r) ℂ)
    (e1 : ∀ a i, B' a i = ∑ c, star (v a c) * B c i)
    (e2 : ∀ a b, ∑ c, v a c * (S c b - herm (Hb k) (B b) (B c) / 2) =
      ∑ d, (S' a d - herm (Hb k) (B' d) (B' a) / 2) * star (v⁻¹ b d))
    (e3 : ∀ i b, B b i = ∑ d, B' d i * star (v⁻¹ b d)) :
    uEmb k r v * pEl k r B S = pEl k r B' S' * uEmb k r v := by sorry
