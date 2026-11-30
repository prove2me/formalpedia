-- Prove2me | Theorems.hex_2b.hex_e9.Thm_GlobalTheory_Amp_StabHaar_uEmb_pEl
-- name    : GlobalTheory.Amp.StabHaar.uEmb_pEl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:18:55.580503+00:00
-- url     : https://prove2.me/theorems/2be9c4a1-37aa-51b1-aec7-692fddc71bc3
-- title:
--   Stab Haar: u Emb p El
-- statement:
--   The Stab Haar construction uses the u Emb p El property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerHaarUnimodularNormal.lean#L156-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerHaarUnimodularNormal.lean#L156-L170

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

theorem GlobalTheory.Amp.StabHaar.uEmb_pEl (v : Matrix (Fin r) (Fin r) ℂ) (hv : IsUnit v.det) (B : Matrix (Fin r) (Fin (k + 1)) ℂ)
    (S : Matrix (Fin r) (Fin r) ℂ) :
    uEmb k r v * pEl k r B S = pEl k r (vᴴᵀ * B : Matrix _ _ ℂ) (v * S * vᴴ) * uEmb k r v := by sorry
