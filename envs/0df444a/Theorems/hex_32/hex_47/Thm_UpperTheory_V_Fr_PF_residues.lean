-- Prove2me | Theorems.hex_32.hex_47.Thm_UpperTheory_V_Fr_PF_residues
-- name    : UpperTheory.V.Fr.PF.residues
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:15.525368+00:00
-- url     : https://prove2.me/theorems/32479c85-1ac8-4529-b69a-ce6c0ce6b8dc
-- title:
--   PF: residues
-- statement:
--   The PF construction uses the residues property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean#L73-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean#L73-L157

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.PF
variable {G C K : Type} [Monoid G] [CommRing C] [CommRing K] [Algebra C K] {n : ℕ}
  (r : G →* Matrix (Fin n) (Fin n) K)
variable {r}

theorem UpperTheory.V.Fr.PF.residues {k : Type} [Field k] [Algebra C k] (hinj : Function.Injective (algebraMap C K))
    (hE : ∀ i, Matrix.single i i (1 : K) ∈ Submodule.span C (Set.range r)) (χ : Fin n → G →* k)
    (ht : ∀ g, ∃ c, algebraMap C K c = (r g).trace ∧ algebraMap C k c = ∑ j, χ j g) (g₀ g₁ : G) (δ : Fin n → C)
    (hD : r g₀ - r g₁ = diagonal fun i => algebraMap C K (δ i))
    (hd : ∀ j, χ j g₀ - χ j g₁ = algebraMap C k (δ j)) (hδ : Function.Injective fun j => algebraMap C k (δ j)) :
    (∀ g i, ∃ c, algebraMap C K c = r g i i ∧ algebraMap C k c = χ i g) ∧
    ∀ i j, i ≠ j → ∀ x ∈ Submodule.span C (Set.range fun g => r g i j),
      ∀ y ∈ Submodule.span C (Set.range fun g => r g j i), ∃ c, algebraMap C K c = x * y ∧ algebraMap C k c = 0 := by sorry
