-- Prove2me | Theorems.hex_45.hex_19.Thm_P2M_GlobalTheory_ParahoricVec_exists_parahoricVec_prod__detRep_c0a4a90eaa49
-- name    : P2M_GlobalTheory_ParahoricVec_exists_parahoricVec_prod__detRep_c0a4a90eaa49
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:55:35.4035+00:00
-- url     : https://prove2.me/theorems/4519e5af-d295-4462-95df-1cb39e81b130
-- title:
--   P2 M Global Theory Parahoric Vec exists parahoric Vec prod  det Rep c0a4a90eaa49: P2 M Global Theory Parahoric Vec exists parahoric Vec prod  det Rep c0a4a90eaa49
-- statement:
--   The P2 M Global Theory Parahoric Vec exists parahoric Vec prod  det Rep c0a4a90eaa49 construction uses the P2 M Global Theory Parahoric Vec exists parahoric Vec prod  det Rep c0a4a90eaa49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsBiequivariant.lean#L113-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsBiequivariant.lean#L113-L178

import Mathlib
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsParahoricVec
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.StepData ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ParahoricVec
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {r t : ℕ}
local notation "e₀" => stdSum (rfl : r + t = r + t)
local notation "E₀" => two (stdSum (rfl : r + t = r + t))

theorem P2M_GlobalTheory_ParahoricVec_exists_parahoricVec_prod__detRep_c0a4a90eaa49 : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (χ : kˣ →* ℂˣ), IsSmoothChar χ → IsTame χ → ∃ v, v ≠ 0 ∧ IsParahoricVec χ (prod₂ (detRep (Fin r) (1 : kˣ →* ℂˣ)) (detRep (Fin t) χ)) v := by sorry

alias «GlobalTheory».«ParahoricVec».«exists_parahoricVec_prod₂_detRep» := P2M_GlobalTheory_ParahoricVec_exists_parahoricVec_prod__detRep_c0a4a90eaa49
