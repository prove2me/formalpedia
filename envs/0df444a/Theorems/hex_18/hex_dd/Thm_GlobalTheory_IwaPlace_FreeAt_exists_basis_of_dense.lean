-- Prove2me | Theorems.hex_18.hex_dd.Thm_GlobalTheory_IwaPlace_FreeAt_exists_basis_of_dense
-- name    : GlobalTheory.IwaPlace.FreeAt.exists_basis_of_dense
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:07:54.749033+00:00
-- url     : https://prove2.me/theorems/18ddfe73-a946-5b8e-a249-6d90f1f36804
-- title:
--   Free At: exists basis of dense
-- statement:
--   The Free At construction uses the exists basis of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIntegralBasisOfLatticeAtPlaceStable.lean#L13-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIntegralBasisOfLatticeAtPlaceStable.lean#L13-L154

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.FreeAt

theorem GlobalTheory.IwaPlace.FreeAt.exists_basis_of_dense {A E : Type} [CommRing A] [Field E] [NumberField E] (ι : E →+* A) (ε : A)
    (O : NonUnitalSubring A) (n : ℕ) (Λ : AddSubgroup (Fin n → A)) (hε : ε * ε = ε) (hOε : ∀ a ∈ O, ε * a = a)
    (hint : ∀ u : 𝓞 E, ε * ι u ∈ O)
    (hdense : ∀ T : ℕ, 0 < T → ∀ a ∈ O, ∃ u : 𝓞 E, ∃ z ∈ O, a = ε * ι u + T * z)
    (hframe : ∀ L : Submodule (𝓞 E) (Fin n → E), L.FG → Submodule.span E (L : Set (Fin n → E)) = ⊤ →
      ∃ (B : GL (Fin n) E) (c : E), c ≠ 0 ∧ ε * ι c⁻¹ ∈ O ∧
        (∀ x ∈ L, ∀ i, c * (((B⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ x) i ∈ (algebraMap (𝓞 E) E).range) ∧
        ∀ j, (fun i => c * (B : Matrix (Fin n) (Fin n) E) i j) ∈ L)
    (hst : ∀ a ∈ O, ∀ y ∈ Λ, a • y ∈ Λ)
    (m : ℕ) (hm : 0 < m) (hmΛ : ∀ y : Fin n → A, (∀ i, y i ∈ O) → (m : A) • y ∈ Λ)
    (N : ℕ) (hN : 0 < N) (hNΛ : ∀ y ∈ Λ, ∀ i, (N : A) * y i ∈ O) :
    ∃ β β' : Matrix (Fin n) (Fin n) A, (∀ i j, ε * β i j = β i j) ∧ (∀ i j, ε * β' i j = β' i j) ∧
      β * β' = ε • (1 : Matrix (Fin n) (Fin n) A) ∧ β' * β = ε • (1 : Matrix (Fin n) (Fin n) A) ∧
      ∀ y : Fin n → A, (∀ i, ε * y i = y i) → (y ∈ Λ ↔ ∀ i, (β' *ᵥ y) i ∈ O) := by sorry
