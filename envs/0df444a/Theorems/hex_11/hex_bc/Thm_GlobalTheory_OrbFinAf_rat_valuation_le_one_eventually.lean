-- Prove2me | Theorems.hex_11.hex_bc.Thm_GlobalTheory_OrbFinAf_rat_valuation_le_one_eventually
-- name    : GlobalTheory.OrbFinAf.rat_valuation_le_one_eventually
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:09:18.454487+00:00
-- url     : https://prove2.me/theorems/11bca84b-8fa9-5e6f-b071-c11a18af963c
-- title:
--   Orb Fin Af: rat valuation le one eventually
-- statement:
--   The Orb Fin Af construction uses the rat valuation le one eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCovolumeUnimodular.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCovolumeUnimodular.lean#L10-L23

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_8a.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf

theorem GlobalTheory.OrbFinAf.rat_valuation_le_one_eventually (x : ℚ) :
    ∀ᶠ w : HeightOneSpectrum ℤ in Filter.cofinite, w.valuation ℚ x ≤ 1 := by sorry
