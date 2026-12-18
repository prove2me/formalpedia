-- Prove2me | Theorems.hex_10.hex_6c.Thm_UpperTheory_V_Ws_auGal
-- name    : UpperTheory.V.Ws.auGal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T11:49:03.268992+00:00
-- url     : https://prove2.me/theorems/106c8966-a884-5685-b8e9-e5cb97e6105a
-- title:
--   Ws: au Gal
-- statement:
--   The Ws construction uses the au Gal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AutomorphicCharacters/SupComm.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AutomorphicCharacters/SupComm.lean#L20-L32

import Definitions.hex_1a.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_IsAlgClosureField
import Definitions.hex_51.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AutomorphicCharacters_SupComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp

theorem UpperTheory.V.Ws.auGal :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c) (T : Tower D), IsGalois ℚ T.L ∧ IsSolvable (T.L ≃ₐ[ℚ] T.L) := by sorry
