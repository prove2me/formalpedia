-- Prove2me | Theorems.hex_0b.hex_07.Thm_UpperTheory_V_CA_c3a
-- name    : UpperTheory.V.CA.c3a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:18:38.750771+00:00
-- url     : https://prove2.me/theorems/0b07d8cb-0547-4e09-b895-8e0cd734a366
-- title:
--   CA: c3a
-- statement:
--   The CA construction uses the c3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/HighestWeightSpaceFinite.lean#L8-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/HighestWeightSpaceFinite.lean#L8-L44

import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_cd.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_CplUniq
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Ideal.GoingDown
import Definitions.hex_e9.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_HighestWeightSpaceFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.CA ReciprocityTheory.CA

theorem UpperTheory.V.CA.c3a :
    ∀ {C R : Type} [CommRing C] [IsNoetherianRing C] [CommRing R] [Algebra C R] [IsLocalRing R] (x : Ideal C) [x.IsMaximal], IsCplAt x R → Module.Flat C R ∧ (∀ p : Ideal C, p.IsPrime → p ≤ x → ∃ q : Ideal R, q.IsPrime ∧ q.comap (algebraMap C R) = p) ∧ (∀ q : Ideal R, q.IsPrime → q.comap (algebraMap C R) ≤ x) ∧ (∀ q ∈ minimalPrimes R, q.comap (algebraMap C R) ∈ minimalPrimes C) ∧ ∀ (I : Ideal C), ∀ q ∈ (I.map (algebraMap C R)).minimalPrimes, q.comap (algebraMap C R) ∈ I.minimalPrimes := by sorry
