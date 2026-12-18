-- Prove2me | Theorems.hex_2c.hex_62.Thm_UpperTheory_V_Z_J_D_Dc_coreP
-- name    : UpperTheory.V.Z.J.D.Dc.coreP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:12:54.667649+00:00
-- url     : https://prove2.me/theorems/2c62a0d9-e692-5730-8ac3-4135dc162cd2
-- title:
--   Dc: core P
-- statement:
--   The Dc construction uses the core P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/DecompA.lean#L96-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/DecompA.lean#L96-L133

import Definitions.hex_4f.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_IsTheta
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_05.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsNondegenerateRightInvariantFormOfCompactQu
import Definitions.hex_2e.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UnitaryAdelicGroupTopology
import Definitions.hex_e7.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsCompactFundamentalSetUnitary
import Definitions.hex_f7.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsEquivariantProjectionsOfSumIrreducible
import Definitions.hex_97.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemISupAutomorphicRepsOfInvariantForm
import Definitions.hex_78.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_DecompA
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_da.hex_12.Thm_ReciprocityTheory_ChartRestriction_DS_coreP
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.J UpperTheory.V.Z.J.D UpperTheory.V.Z.J.D.Dc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n m : ℕ} {Y D : Type} [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup D] [Module ℂ D]

theorem UpperTheory.V.Z.J.D.Dc.coreP {κ : Type} [Fintype κ] (A : Submodule ℂ Y) (tf : Y →ₗ[ℂ] D →ₗ[ℂ] (UA E n → ℂ))
    (r : UA E n → D → D) (hinj : ∀ F ∈ A, (∀ ℓ, tf F ℓ = 0) → F = 0)
    (hsur : ∀ Φ : D →ₗ[ℂ] (UA E n → ℂ), (∀ ℓ, IsAutFormU (Φ ℓ)) → (∀ ℓ, ∀ x ∈ infU E n, RU E n x (Φ ℓ) = Φ (r x ℓ)) →
      ∃ F ∈ A, ∀ ℓ, tf F ℓ = Φ ℓ)
    (W : Submodule ℂ (UA E n → ℂ)) (hW : ∀ x, ∀ φ ∈ W, RU E n x φ ∈ W)
    (σ : κ → Submodule ℂ (UA E n → ℂ)) (P : κ → W →ₗ[ℂ] (UA E n → ℂ)) (hσ : ∀ t, ∀ φ ∈ σ t, IsAutFormU φ)
    (hP : ∀ t φ, P t φ ∈ σ t) (hPe : ∀ t x (φ : W), P t ⟨RU E n x φ, hW x φ φ.2⟩ = RU E n x (P t φ))
    (F : Fin m → Y) (hFA : ∀ i, F i ∈ A) (hFW : ∀ i ℓ, tf (F i) ℓ ∈ W)
    (hPs : ∀ i ℓ, ∑ t, P t ⟨tf (F i) ℓ, hFW i ℓ⟩ = tf (F i) ℓ)
    (heq : ∀ i ℓ, ∀ x ∈ infU E n, RU E n x (tf (F i) ℓ) = tf (F i) (r x ℓ)) :
    ∃ G : κ → Fin m → Y, (∀ t i, G t i ∈ A) ∧ (∀ t i ℓ, tf (G t i) ℓ ∈ σ t) ∧ ∑ t, G t = F ∧
      ∀ (T : Y → Y) (k : UA E n) (a : Fin m → Fin m → ℂ), (∀ F ∈ A, T F ∈ A) →
        (∀ F ℓ, tf (T F) ℓ = RU E n k (tf F ℓ)) → (∀ i, ∑ j, a i j • T (F j) = F i) →
        ∀ t i, ∑ j, a i j • T (G t j) = G t i := by sorry
