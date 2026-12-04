-- Prove2me | Theorems.hex_18.hex_8d.Thm_UpperTheory_V_Ws_exists_injective_places_above_l_of_tower
-- name    : UpperTheory.V.Ws.exists_injective_places_above_l_of_tower
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:04:06.071669+00:00
-- url     : https://prove2.me/theorems/188d94da-8157-5579-bb42-a7ebf7e196e6
-- title:
--   Ws: exists injective places above l of tower
-- statement:
--   The Ws construction uses the exists injective places above l of tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RealPlaceConjugation/TowerPl.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RealPlaceConjugation/TowerPl.lean#L8-L37

import Definitions.hex_56.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RbUVal
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_86.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PlaceDict
import Definitions.hex_44.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RealPlaceConjugation_TowerPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Two
open scoped Classical Pointwise

theorem UpperTheory.V.Ws.exists_injective_places_above_l_of_tower :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c) (T : Tower D), ∃ pl : T.ι → HeightOneSpectrum (𝓞 T.F), Function.Injective pl ∧ ∀ v, IsPlaceOver (T.pl v) (pl v) ∧ ((l : ℕ) : 𝓞 T.F) ∈ (pl v).asIdeal := by sorry
