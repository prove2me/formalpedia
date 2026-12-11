-- Prove2me | Theorems.hex_22.hex_58.Thm_UpperTheory_exists_unitaryAutomorphicForm_of_weightVectorValued
-- name    : UpperTheory.exists_unitaryAutomorphicForm_of_weightVectorValued
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T16:06:54.693204+00:00
-- url     : https://prove2.me/theorems/225877a7-df83-584e-bd23-9f1ebc0549aa
-- title:
--   Upper Theory: exists unitary Automorphic Form of weight Vector Valued
-- statement:
--   The Upper Theory construction uses the exists unitary Automorphic Form of weight Vector Valued property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsUnitaryAutomorphicFormOfWeightVectorValued.lean#L30-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsUnitaryAutomorphicFormOfWeightVectorValued.lean#L30-L89

import Mathlib
import Definitions.hex_e1.hex_ad.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsAdmissibleEquivariantFormsRep
import Definitions.hex_5b.hex_f2.Def_Development_AutomorphicArithmetic_DivisorFrames_SpanHighestWeightRepUnitaryGroupRealPointsImageE
import Definitions.hex_4b.hex_0a.Def_Development_AutomorphicArithmetic_DivisorFrames_HasWeightAtOfNeZeroIntertwining
import Definitions.hex_74.hex_43.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsInvariantNondegeneratePairingWeightRepNabl
import Definitions.hex_37.hex_e7.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteDimensionalNablaTAndContinuousWtOp
import Definitions.hex_8b.hex_0b.Def_Development_AutomorphicArithmetic_DivisorFrames_IsAutFormUOfVectorValuedInvariant
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearActionDualWeylTensor
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_e6.hex_bc.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsUnitaryAutomorphicFormOfWeightVectorValued
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.FrameAut Formalism.CohomologicalDescent.DepthNonnegative

theorem UpperTheory.exists_unitaryAutomorphicForm_of_weightVectorValued :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (emb : ι → (E →+* ℂ)), Function.Injective (fun τ => InfinitePlace.mk (emb τ)) →
        ∀ (mu : ι → ℕ → ℕ) (sh : ι → ℤ) (lam : ι → DomWeight n), (∀ τ (a : Fin n), (lam τ).w a = (mu τ a : ℤ) + sh τ) →
        ∀ (B : (UA E n → ℂ) →ₗ⋆[ℂ] (UA E n → ℂ) →ₗ[ℂ] ℂ), (∀ φ, IsAutFormU φ → φ ≠ 0 → 0 < (B φ φ).re) →
        (∀ k ∈ finU E n, ∀ φ ψ, IsAutFormU φ → IsAutFormU ψ → B (RU E n k φ) (RU E n k ψ) = B φ ψ) →
        ∀ F1 : UA E n → NablaT ℂ n mu, F1 ≠ 0 →
        (∀ γ ∈ ratU E n, ∀ g, F1 (γ * g) = wtOp ℂ n mu sh (fun τ => cEmb (emb τ) γ) (F1 g)) →
        (∀ x ∈ infU E n, ∀ g, F1 (g * x) = F1 g) → (∀ᶠ y in nhds (1 : UA E n), ∀ g, F1 (g * y) = F1 g) →
        ∃ π : Submodule ℂ (UA E n → ℂ), IsAutRepU π ∧ (∀ τ, HasWeightAt π (emb τ) (lam τ)) ∧ ∃ φ ∈ π, φ ≠ 0 ∧
          ∀ (κ : Type) (s : Finset κ) (y : κ → UA E n) (c : ℂ), (∀ i ∈ s, y i ∈ finU E n) →
            (∀ g, ∑ i ∈ s, F1 (g * y i) = c • F1 g) → ∑ i ∈ s, RU E n (y i) φ = c • φ := by sorry
