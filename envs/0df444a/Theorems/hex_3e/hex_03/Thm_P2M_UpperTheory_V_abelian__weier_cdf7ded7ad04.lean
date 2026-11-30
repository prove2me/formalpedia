-- Prove2me | Theorems.hex_3e.hex_03.Thm_P2M_UpperTheory_V_abelian__weier_cdf7ded7ad04
-- name    : P2M_UpperTheory_V_abelian__weier_cdf7ded7ad04
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:42:32.242352+00:00
-- url     : https://prove2.me/theorems/3e03830d-a19f-5ddb-a795-ea95f8b10b16
-- title:
--   P2 M Upper Theory V abelian  weier cdf7ded7ad04: P2 M Upper Theory V abelian  weier cdf7ded7ad04
-- statement:
--   The P2 M Upper Theory V abelian  weier cdf7ded7ad04 construction uses the P2 M Upper Theory V abelian  weier cdf7ded7ad04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/Weier.lean#L8-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/Weier.lean#L8-L27

import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton
import Definitions.hex_8c.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_MuDvd
import Definitions.hex_03.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_Weier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries IsLocalRing UpperTheory.V.abelian₂
open IsDiscreteValuationRing (addVal)
open scoped Pointwise TensorProduct Topology

theorem P2M_UpperTheory_V_abelian__weier_cdf7ded7ad04 :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (ϖ : O), Irreducible ϖ → ∀ f : O⟦X⟧, f ≠ 0 →
      ∃ (m : ℕ) (P : Polynomial O) (U : O⟦X⟧), mu f = m ∧ P.IsDistinguishedAt (maximalIdeal O) ∧ P.natDegree = lam f ∧
        IsUnit U ∧ f = C ϖ ^ m * (P : O⟦X⟧) * U := by sorry

alias «UpperTheory».«V».«abelian₂».«weier» := P2M_UpperTheory_V_abelian__weier_cdf7ded7ad04
