-- Prove2me | Theorems.hex_14.hex_b6.Thm_UpperTheory_V_CA_cpl_uniq
-- name    : UpperTheory.V.CA.cpl_uniq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:07:47.912811+00:00
-- url     : https://prove2.me/theorems/14b64c5a-fb36-449f-b88f-5309dedbd525
-- title:
--   CA: cpl uniq
-- statement:
--   The CA construction uses the cpl uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/CplUniq.lean#L74-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/CplUniq.lean#L74-L81

import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_CplIs
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Nakayama
import Definitions.hex_39.hex_0d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LevelOfCongruence
import Definitions.hex_cd.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_CplUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.CA ReciprocityTheory.CA

theorem UpperTheory.V.CA.cpl_uniq :
    ∀ {C R : Type} [CommRing C] [IsNoetherianRing C] [CommRing R] [Algebra C R] [IsLocalRing R] (x : Ideal C) [x.IsMaximal], IsCplAt x R → (∀ (T : Type) [CommRing T] (J : Ideal T) [IsAdicComplete J T] (f : C →+* T), x ≤ J.comap f → ∃! F : R →+* T, F.comp (algebraMap C R) = f ∧ maximalIdeal R ≤ J.comap F) ∧ Nonempty (R ≃ₐ[C] Cpl x) ∧ x.map (algebraMap C R) = maximalIdeal R := by sorry
