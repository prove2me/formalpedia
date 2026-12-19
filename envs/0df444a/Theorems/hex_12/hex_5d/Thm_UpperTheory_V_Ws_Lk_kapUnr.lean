-- Prove2me | Theorems.hex_12.hex_5d.Thm_UpperTheory_V_Ws_Lk_kapUnr
-- name    : UpperTheory.V.Ws.Lk.kapUnr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T14:39:24.955599+00:00
-- url     : https://prove2.me/theorems/125dbb52-9cfc-518d-b4ed-a4c83938b3ac
-- title:
--   Lk: kap Unr
-- statement:
--   The Lk construction uses the kap Unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/UnipotentIdempotents/KapUnr.lean#L6-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/UnipotentIdempotents/KapUnr.lean#L6-L35

import Definitions.hex_a4.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_UnipotentIdempotents_TCont
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_75.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_UnipotentIdempotents_KapUnr
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp UpperTheory.V.Ws.Lk

theorem UpperTheory.V.Ws.Lk.kapUnr :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {D : Raw Ω c} {T : Tower D} (P : Pre T), D.Good → (∀ A : ValuationSubring Ω, ¬ A.valuation (l : Ω) < 1 → Ine (F := T.L) A ≤ P.tL.ker) ∧ (∀ A, Raw.Away D.S A → Ine (F := T.L) A ≤ P.κ.ker) ∧ ∃ m : ℕ, l.Coprime m ∧ ∀ A : ValuationSubring Ω, ¬ A.valuation (l : Ω) < 1 → ∀ g ∈ Ine (F := T.L) A, P.κ g ^ m = 1 := by sorry
