-- Prove2me | Theorems.hex_31.hex_b1.Thm_GlobalTheory_KapOrb_pullLat_mul_of_mem_KGL
-- name    : GlobalTheory.KapOrb.pullLat_mul_of_mem_KGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:01:55.413284+00:00
-- url     : https://prove2.me/theorems/31b14fca-0bd2-5be5-80ec-c590689bed89
-- title:
--   Kap Orb: pull Lat mul of mem KGL
-- statement:
--   The Kap Orb construction uses the pull Lat mul of mem KGL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackOfTranslatedStandardLatticeMulIntegralGL.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackOfTranslatedStandardLatticeMulIntegralGL.lean#L20-L35

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_4f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackOfTranslatedStandardLatticeMulIntegralGL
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
open GlobalTheory GlobalTheory.KapOrb

theorem GlobalTheory.KapOrb.pullLat_mul_of_mem_KGL : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E) (K : GlobalTheory.UnitLemma.UQ) (B : GlobalTheory.UnitLemma.InvAlg K) (n : ℕ) (ψ : B.A ≃+ (Fin n → w.adicCompletion E)) (g k : GLw n w), k ∈ GlobalTheory.LFun.KGL w n → pullLat w B ψ (g * k) = pullLat w B ψ g := by sorry
