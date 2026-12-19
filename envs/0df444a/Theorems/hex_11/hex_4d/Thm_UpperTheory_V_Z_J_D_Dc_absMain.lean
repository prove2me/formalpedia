-- Prove2me | Theorems.hex_11.hex_4d.Thm_UpperTheory_V_Z_J_D_Dc_absMain
-- name    : UpperTheory.V.Z.J.D.Dc.absMain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T12:11:40.918882+00:00
-- url     : https://prove2.me/theorems/114dd800-61fd-5177-8c57-8e0811b94fa1
-- title:
--   Dc: abs Main
-- statement:
--   The Dc construction uses the abs Main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/DecompA.lean#L137-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/DecompA.lean#L137-L187

import Definitions.hex_4f.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_IsTheta
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_05.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsNondegenerateRightInvariantFormOfCompactQu
import Definitions.hex_2e.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UnitaryAdelicGroupTopology
import Definitions.hex_e7.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsCompactFundamentalSetUnitary
import Definitions.hex_f7.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsEquivariantProjectionsOfSumIrreducible
import Definitions.hex_97.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemISupAutomorphicRepsOfInvariantForm
import Definitions.hex_78.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_DecompA
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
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
open GlobalTheory.DefU

theorem UpperTheory.V.Z.J.D.Dc.absMain {I J : Type} [Fintype J] [FiniteDimensional ℂ D] (A : Submodule ℂ Y) (tf : Y →ₗ[ℂ] D →ₗ[ℂ] (UA E n → ℂ))
    (r : UA E n → D → D) (hinj : ∀ F ∈ A, (∀ ℓ, tf F ℓ = 0) → F = 0)
    (hsur : ∀ Φ : D →ₗ[ℂ] (UA E n → ℂ), (∀ ℓ, IsAutFormU (Φ ℓ)) → (∀ ℓ, ∀ x ∈ infU E n, RU E n x (Φ ℓ) = Φ (r x ℓ)) →
      ∃ F ∈ A, ∀ ℓ, tf F ℓ = Φ ℓ)
    (T : I → Y → Y) (k : I → UA E n) (a : I → Fin m → Fin m → ℂ) (hTA : ∀ u, ∀ F ∈ A, T u F ∈ A)
    (hT : ∀ u F ℓ, tf (T u F) ℓ = RU E n (k u) (tf F ℓ)) (Kf : Submodule ℂ (UA E n → ℂ))
    (Pw : Submodule ℂ (UA E n → ℂ) → Prop)
    (haut : ∀ F : Fin m → Y, (∀ i, F i ∈ A) → (∀ u i, ∑ j, a u i j • T u (F j) = F i) → ∀ i ℓ, IsAutFormU (tf (F i) ℓ))
    (heq : ∀ G ∈ A, ∀ ℓ, ∀ x ∈ infU E n, RU E n x (tf G ℓ) = tf G (r x ℓ))
    (hfix : ∀ F : Fin m → Y, (∀ i, F i ∈ A) → (∀ u i, ∑ j, a u i j • T u (F j) = F i) → ∀ i ℓ, tf (F i) ℓ ∈ Kf)
    (hwt : ∀ σ, IsAutRepU σ → ∀ F : Fin m → Y, (∀ i, F i ∈ A) → (∀ u i, ∑ j, a u i j • T u (F j) = F i) → F ≠ 0 →
      (∀ i ℓ, tf (F i) ℓ ∈ σ) → Pw σ)
    (σ : J → Submodule ℂ (UA E n → ℂ)) (hσ : ∀ j, IsAutRepU (σ j)) (hind : iSupIndep σ)
    (hcov : ∀ π, IsAutRepU π → Pw π → π ⊓ Kf ≤ ⨆ j, σ j)
    (F : Fin m → Y) (hFA : ∀ i, F i ∈ A) (hF : ∀ u i, ∑ j, a u i j • T u (F j) = F i) :
    ∃ G : J → Fin m → Y, (∀ j i, G j i ∈ A) ∧ (∀ j u i, ∑ l, a u i l • T u (G j l) = G j i) ∧
      (∀ j i ℓ, tf (G j i) ℓ ∈ σ j) ∧ ∑ j, G j = F := by sorry
