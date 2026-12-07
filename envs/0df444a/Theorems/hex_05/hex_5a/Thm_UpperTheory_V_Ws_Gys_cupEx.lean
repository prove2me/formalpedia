-- Prove2me | Theorems.hex_05.hex_5a.Thm_UpperTheory_V_Ws_Gys_cupEx
-- name    : UpperTheory.V.Ws.Gys.cupEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:51:36.763267+00:00
-- url     : https://prove2.me/theorems/055a745b-fba9-595b-92b8-396dd24e3ff1
-- title:
--   Gys: cup Ex
-- statement:
--   The Gys construction uses the cup Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/GysinPsOf.lean#L13-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/GysinPsOf.lean#L13-L30

import Definitions.hex_8c.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_CoefFacts
import Definitions.hex_a6.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_CupRaw
import Definitions.hex_98.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_OpenKer
import Definitions.hex_d4.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_CupNorm
import Definitions.hex_87.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_CupSwap
import Definitions.hex_ce.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_SuppMMono
import Definitions.hex_7a.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_DataAl
import Definitions.hex_e3.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_RootCharactersNeOneAtBasepoint
import Definitions.hex_84.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ContResQ
import Definitions.hex_7e.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_GysinPsOf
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

theorem UpperTheory.V.Ws.Gys.cupEx (P : CohomologyHyp) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l}
    (D : Raw Ω c) (T : Tower D) (hT : T.Fit) (k : Type) [Field k] (a : c.O →+* k) (ha : ∀ x ∈ maximalIdeal c.O, a x = 0)
    (W : Finset ℕ) (hW : ∀ w ∈ W, w.Prime ∧ T.Splits w) (w w' : ℤ × ℤ) (h1 : a ((T.fr W).rt w T.g0) ≠ 1)
    (h2 : a ((T.fr W).rt (w + w') T.g0) ≠ 1) (J : Type) [Finite J] (y : J → G T.F Ω → k)
    (hy : ∀ j, (T.fr W).Coc a w' (y j) ∧ y j T.g0 = 0) :
    ∃ W' : Finset ℕ, W ⊆ W' ∧ (∀ w ∈ W', w.Prime ∧ T.Splits w) ∧ (∀ j, (T.fr W').Coc a w' (y j)) ∧
      ∃ (x : G T.F Ω → k) (m : T.ι → k), (T.fr W').Coc a w x ∧ x T.g0 = 0 ∧ (T.fr W').LocTriv a w x m ∧ (∃ g, x g ≠ 0) ∧
        ∀ j, ∃ z, (T.fr W').Cup a w w' x (y j) z m ∧ z T.g0 = 0 := by sorry
