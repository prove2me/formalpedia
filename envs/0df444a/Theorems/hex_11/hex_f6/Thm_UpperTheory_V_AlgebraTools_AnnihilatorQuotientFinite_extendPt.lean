-- Prove2me | Theorems.hex_11.hex_f6.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_extendPt
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.extendPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:28:01.557063+00:00
-- url     : https://prove2.me/theorems/11f6af6e-5e53-5598-a49f-e4acf4af87b6
-- title:
--   Annihilator Quotient Finite: extend Pt
-- statement:
--   The Annihilator Quotient Finite construction uses the extend Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/ExtendPt.lean#L5-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/ExtendPt.lean#L5-L7

import Mathlib
import Definitions.hex_9f.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExtendPt
import Definitions.hex_f0.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_ExtendPt
import Theorems.hex_88.hex_b1.Thm_UpperTheory_Reformulated_B_Qi4_extendPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.extendPt :
    ∀ (O Λ T K : Type) [CommRing O] [CommRing Λ] [CommRing T] [Field K] [IsAlgClosed K] [Algebra O Λ] [Algebra O T] [Algebra Λ T] [IsScalarTower O Λ T] [Algebra O K] [Algebra.IsIntegral Λ T] (P : Ideal T) (y : Λ →ₐ[O] K), P.comap (algebraMap Λ T) ≤ RingHom.ker y → ∃ x : T →ₐ[O] K, P ≤ RingHom.ker x ∧ ∀ a, x (algebraMap Λ T a) = y a := by sorry
