-- Prove2me | Theorems.hex_34.hex_dc.Thm_GlobalTheory_T_pullbackLattice_mul_eq_mulLeftImage
-- name    : GlobalTheory.T.pullbackLattice_mul_eq_mulLeftImage
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:09:01.775124+00:00
-- url     : https://prove2.me/theorems/34dc2c00-5e55-5b9a-9e28-355c8340ebad
-- title:
--   T: pullback Lattice mul eq mul Left Image
-- statement:
--   The T construction uses the pullback Lattice mul eq mul Left Image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackLatticeMulEqMulLeftImageStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackLatticeMulEqMulLeftImageStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ff.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackLatticeMulEqMulLeftImage
import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_7f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackLatticeMulEqMulLeftImageStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pullbackLattice_mul_eq_mulLeftImage : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E) (K : GlobalTheory.UnitLemma.UQ) (B : GlobalTheory.UnitLemma.InvAlg K) (n : ℕ) (ψ : B.A ≃+ (Fin n → w.adicCompletion E)) (h g : GLw n w) (a : B.Aˣ), (∀ y, ψ ((a : B.A) * y) = h.val *ᵥ ψ y) → pullLat w B ψ (h * g) = GlobalTheory.UnitLemma.mulLat K.O (a : B.A) (pullLat w B ψ g) := by sorry
