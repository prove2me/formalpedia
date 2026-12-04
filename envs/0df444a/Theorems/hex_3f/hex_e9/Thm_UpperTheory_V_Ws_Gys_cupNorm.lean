-- Prove2me | Theorems.hex_3f.hex_e9.Thm_UpperTheory_V_Ws_Gys_cupNorm
-- name    : UpperTheory.V.Ws.Gys.cupNorm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:44:01.229138+00:00
-- url     : https://prove2.me/theorems/3fe949c1-08a0-5356-855a-08a12e3482ca
-- title:
--   Gys: cup Norm
-- statement:
--   The Gys construction uses the cup Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/CupNorm.lean#L21-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/CupNorm.lean#L21-L64

import Definitions.hex_91.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_MemRamLine
import Definitions.hex_d4.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_CupNorm
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Gys.cupNorm :
    ∀ {O Γ k : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [Field k] (Φ : Fr O Γ) (a : O →+* k), Φ.Ok a → ∀ (w w' : ℤ × ℤ), a (Φ.rt w Φ.g0) ≠ 1 → a (Φ.rt (w + w') Φ.g0) ≠ 1 → ∀ (J : Type) (y : J → Γ → k), (∀ j, Φ.Coc a w' (y j) ∧ y j Φ.g0 = 0) →
      ∀ (x : Γ → k) (m : Φ.ι → k), Φ.Coc a w x → Φ.LocTriv a w x m → (∀ j, ∃ z, Φ.Cup a w w' x (y j) z m) →
        ∃ (x' : Γ → k) (m' : Φ.ι → k), Φ.Coc a w x' ∧ x' Φ.g0 = 0 ∧ Φ.LocTriv a w x' m' ∧ (∀ g, a (Φ.rt w g) = 1 → x' g = x g) ∧
          ∀ j, ∃ z, Φ.Cup a w w' x' (y j) z m' ∧ z Φ.g0 = 0 := by sorry
