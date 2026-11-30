-- Prove2me | Theorems.hex_33.hex_ac.Thm_UpperTheory_V_FW_core
-- name    : UpperTheory.V.FW.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:28:29.959285+00:00
-- url     : https://prove2.me/theorems/33ac5cd7-5aad-4080-b959-2ae190a89208
-- title:
--   FW: core
-- statement:
--   The FW construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FerreroWashingtonIndex/CardRangeInfTorsionLeIndexPow.lean#L64-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FerreroWashingtonIndex/CardRangeInfTorsionLeIndexPow.lean#L64-L105

import Definitions.hex_61.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_TwSingle
import Definitions.hex_fa.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_NilCard
import Definitions.hex_8a.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_CardTors
import Definitions.hex_13.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_CardRangeInfTorsionLeIndexPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.FW

theorem UpperTheory.V.FW.core :
    ∀ (l : ℕ) [Fact l.Prime] (G C : Type) [CommGroup G] [CommGroup C] [Finite C] (ρ : Representation ℤ G (Additive C)) (J γ : G) (Jc γc : C →* C) (θ : MonoidAlgebra ℤ G) (N : ℕ), J * J = 1 → (∀ x, ρ J (Additive.ofMul x) = Additive.ofMul (Jc x)) → (∀ x, ρ γ (Additive.ofMul x) = Additive.ofMul (γc x)) → ρ.asAlgebraHom (θ * (1 - MonoidAlgebra.of ℤ G J)) = 0 → (MonoidAlgebra.of ℤ G γ - 1) ^ N ∈ Ideal.span {θ, 1 + MonoidAlgebra.of ℤ G J, (l : MonoidAlgebra ℤ G)} → Nat.card (difR Jc ⊓ torK C l : Subgroup C) ≤ (powR C l ⊔ difR γc).index ^ N := by sorry
