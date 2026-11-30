-- Prove2me | Theorems.hex_06.hex_3b.Thm_UpperTheory_V_CA_cpl_quot
-- name    : UpperTheory.V.CA.cpl_quot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:30:57.156705+00:00
-- url     : https://prove2.me/theorems/063b3ec0-4a59-58a1-8d03-9dca65dbbcd4
-- title:
--   CA: cpl quot
-- statement:
--   The CA construction uses the cpl quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/CplQuot.lean#L41-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/CplQuot.lean#L41-L101

import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_cd.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_CplUniq
import Definitions.hex_f0.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_CplQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.CA ReciprocityTheory.CA

theorem UpperTheory.V.CA.cpl_quot :
    ∀ {C R : Type} [CommRing C] [IsNoetherianRing C] [CommRing R] [Algebra C R] [IsLocalRing R] (x : Ideal C) [x.IsMaximal], IsCplAt x R → ∀ (C' R' : Type) [CommRing C'] [CommRing R'] [Algebra C' R'] [IsLocalRing R'] (π : C →+* C') (x' : Ideal C'), Function.Surjective π → x'.comap π = x → IsCplAt x' R' → ∃ F : R →+* R', Function.Surjective F ∧ F.comp (algebraMap C R) = (algebraMap C' R').comp π ∧ RingHom.ker F = (RingHom.ker π).map (algebraMap C R) := by sorry
