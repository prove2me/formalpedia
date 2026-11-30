-- Prove2me | Theorems.hex_0a.hex_e1.Thm_UpperTheory_V_Loc_R0_basis_of_unit
-- name    : UpperTheory.V.Loc.R0.basis_of_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:28:42.02439+00:00
-- url     : https://prove2.me/theorems/0ae1fc0d-d566-4c8b-94ed-31ff0f96f838
-- title:
--   R0: basis of unit
-- statement:
--   The R0 construction uses the basis of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/BasisOfUnit.lean#L39-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/BasisOfUnit.lean#L39-L76

import Mathlib
import Definitions.hex_8b.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_BasisOfUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.R0
variable {Q E F B H : Type} [Field Q] [Field E] [Algebra Q E] [Field F] [Algebra Q F]
  [CommRing B] [Algebra Q B] [Algebra F B] [IsScalarTower Q F B]

theorem UpperTheory.V.Loc.R0.basis_of_unit [FiniteDimensional Q E] [Nontrivial B] (a : H → B ≃ₐ[Q] B)
    (ha : ∀ b, (∀ g, a g b = b) → ∃ c : F, algebraMap F B c = b) (κ : H → E)
    (T : H → E ⊗[Q] B →ₗ[E] E ⊗[Q] B) (hT : ∀ g v b, T g (v ⊗ₜ[Q] b) = (κ g * v) ⊗ₜ[Q] a g b)
    (S : E ⊗[Q] F →ₗ[Q] Module.End Q (E ⊗[Q] B))
    (hS : ∀ e f v b, S (e ⊗ₜ[Q] f) (v ⊗ₜ[Q] b) = (e • v) ⊗ₜ[Q] (f • b))
    (x : E ⊗[Q] B) (hu : IsUnit x) (hx : ∀ g, T g x = x) (y : E ⊗[Q] B) (hy : ∀ g, T g y = y) :
    ∃! c : E ⊗[Q] F, y = S c x := by sorry
