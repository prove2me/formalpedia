-- Prove2me | Theorems.hex_00.hex_0c.Thm_GlobalTheory_KapOrb_PullInj_mem_pullLat_iff
-- name    : GlobalTheory.KapOrb.PullInj.mem_pullLat_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:02:21.24004+00:00
-- url     : https://prove2.me/theorems/000ce9d6-9c75-5446-9399-1cb3e614d226
-- title:
--   Pull Inj: mem pull Lat iff
-- statement:
--   The Pull Inj construction uses the mem pull Lat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackLatticeEqIffSameIntegralGLCoset.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackLatticeEqIffSameIntegralGLCoset.lean#L27-L39

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackLatticeEqIffSameIntegralGLCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KapOrb GlobalTheory.KapOrb.PullInj
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.KapOrb.PullInj.mem_pullLat_iff (w : Pl E) {K : GlobalTheory.UnitLemma.UQ} {e : K.E ≃+* w.adicCompletion E} (hB : Bridge w K e)
    (B : GlobalTheory.UnitLemma.InvAlg K) {n : ℕ} (ψ : B.A ≃+ (Fin n → w.adicCompletion E))
    (hψ : ∀ (c : K.E) (y : B.A), ψ (c • y) = e c • ψ y) (g : GLw n w) (y : B.A) :
    y ∈ pullLat w B ψ g ↔ ∀ i, ((g⁻¹ : GLw n w).val *ᵥ ψ y) i ∈ w.adicCompletionIntegers E := by sorry
