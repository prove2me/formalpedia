-- Prove2me | Theorems.hex_03.hex_ef.Thm_GlobalTheory_T_pullbackThetaFamilyGaloisTwist_fixes_integralFamily
-- name    : GlobalTheory.T.pullbackThetaFamilyGaloisTwist_fixes_integralFamily
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:14:35.427549+00:00
-- url     : https://prove2.me/theorems/03ef9440-5e91-51f3-82a4-2e2b5ce08b36
-- title:
--   T: pullback Theta Family Galois Twist fixes integral Family
-- statement:
--   The T construction uses the pullback Theta Family Galois Twist fixes integral Family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackThetaFamilyGaloisTwistFixesIntegralFamilStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackThetaFamilyGaloisTwistFixesIntegralFamilStatement.lean#L10-L11

import Mathlib
import Definitions.hex_1e.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaFamilyGaloisTwistFixesIntegralFamil
import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaFamilyGaloisTwistFixesIntegralFamilStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.Conj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pullbackThetaFamilyGaloisTwist_fixes_integralFamily : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D : DegPre R) (N : ℕ) (σ : Kb R →ₐ[FractionRing R] Kb R) (F₀ : IntFam I D N) (s : Fam D (Kb R) N), F₀.Over s → famTw D N σ s = s := by sorry
