-- Prove2me | Theorems.hex_2d.hex_64.Thm_UpperTheory_V_Cu_ReductionTangentLimit_oneOddA
-- name    : UpperTheory.V.Cu.ReductionTangentLimit.oneOddA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:31.494594+00:00
-- url     : https://prove2.me/theorems/2d648e69-2ad4-5373-acdf-4bc04206ad4d
-- title:
--   Reduction Tangent Limit: one Odd A
-- statement:
--   The Reduction Tangent Limit construction uses the one Odd A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PRedTanA.lean#L98-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PRedTanA.lean#L98-L158

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_97.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanFlow
import Definitions.hex_a8.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PRedTanA
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Cu
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.ReductionTangentLimit

theorem UpperTheory.V.Cu.ReductionTangentLimit.oneOddA {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] (Φ : Fr O Γ) {k : Type} [Field k]
    (a : O →+* k) (hok : Φ.Ok a) (b : Φ.ι → k) (hb : ∀ v, b v ≠ 0)
    (hχ : ∀ v, ∀ s ∈ Φ.Gv v, a (Φ.χ 0 s) = a (Φ.χ 1 s)) (S : Finset (ℤ × ℤ)) (hS : S ∈ redTypes)
    (h : -wPs ∈ S ∨ (-wBe ∈ S ∧ -wTh ∈ S ∧ S ≠ yY)) :
    ∃ i₀ j₀ : Fin 4, wt i₀ j₀ ∈ oddRoots ∧ ∀ x ∈ Φ.Tan S (cA Φ a b), (∀ g, x.1 g i₀ j₀ = 0) →
      (∀ g, x.1 g 0 0 = 0) → (∀ g, x.1 g 1 1 = 0) → ∀ i j : Fin 4, i ≤ j.rev → wt i j ∈ oddRoots →
        ∃ n, Φ.LocTriv a (wt i j) (fun g => x.1 g i j) n := by sorry
