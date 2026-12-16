-- Prove2me | Theorems.hex_14.hex_e5.Thm_GlobalTheory_TorCls_centraliser_at_p
-- name    : GlobalTheory.TorCls.centraliser_at_p
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:35:52.799739+00:00
-- url     : https://prove2.me/theorems/14e5a729-2d3e-509e-b2da-8d364006eec0
-- title:
--   Tor Cls: centraliser at p
-- statement:
--   The Tor Cls construction uses the centraliser at p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryCentralizerOfCommutePadicPointsSpli.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryCentralizerOfCommutePadicPointsSpli.lean#L8-L9

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
import Definitions.hex_c8.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointsSimilitudeGLProductBijectiveStatement
import Definitions.hex_89.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryCentralizerOfCommutePadicPointsSpli
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical

theorem GlobalTheory.TorCls.centraliser_at_p : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (β : G.Cˣ), sh G β = β → ∀ (y₀ : grp G β) (c : Gr G 1), c * toP1 G β y₀ = toP1 G β y₀ * c → ∃ z : (ℚ_[p] ⊗[ℚ] G.C)ˣ × ℚ_[p]ˣ, InT G ℚ_[p] β (((y₀ : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) z ∧ psiP G z = c := by sorry
