-- Prove2me | Theorems.hex_22.hex_bf.Thm_GlobalTheory_CutDet_length_sol_le
-- name    : GlobalTheory.CutDet.length_sol_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:15:36.232942+00:00
-- url     : https://prove2.me/theorems/22bfad26-742b-5588-802c-233cfff5d4b7
-- title:
--   Cut Det: length sol le
-- statement:
--   The Cut Det construction uses the length sol le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeQuotientLeCocycleSpanDeterminant.lean#L77-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeQuotientLeCocycleSpanDeterminant.lean#L77-L142

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_eb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemCoeffSub
import Definitions.hex_9a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLenStatement
import Definitions.hex_f7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutValueMemHeckeValueIdealOffSupportStatement
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmer
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeQuotientLeCocycleSpanDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
noncomputable section
open GlobalTheory GlobalTheory.CutDet
open scoped Kronecker
variable {O : Type} [CommRing O] [IsDomain O]

theorem GlobalTheory.CutDet.length_sol_le [IsPrincipalIdealRing O] {M Γ : Type} [Ring M] [Algebra O M] (A : Subalgebra O M)
    {d g : ℕ} (ψ : A →ₐ[O] Matrix (Fin d) (Fin d) O) (ψ' : M → Matrix (Fin d) (Fin d) O)
    (hψ : ∀ a : A, ψ a = ψ' a) (y : Γ → M) (γ : Fin g → Γ) (Y Z : M → Prop)
    (hY : ∀ m, Y m → ∃ θ : Fin g → A, m = ∑ q, (θ q : M) * y (γ q))
    (Rel : Submodule A (Fin g → A)) (hRel : ∀ θ : Fin g → A, Z (∑ q, (θ q : M) * y (γ q)) → θ ∈ Rel)
    (hZ : Z 0) :
    Module.length O ↥(⨅ θ ∈ Rel, LinearMap.ker (∑ q : Fin g, (matKO (ψ (θ q))).comp
      (LinearMap.proj q : (Fin g → KOG O d) →ₗ[O] KOG O d))) ≤
    Module.length O ↥(Submodule.span O {c : Γ → KOG O d | ∃ φ : M →ₗ[O] KOG O d,
      (∀ a, a ∈ A → ∀ m, Y m → φ (a * m) = matKO (ψ' a) (φ m)) ∧
      (∀ m, Y m → Z m → φ m = 0) ∧ c = fun s => φ (y s)}) := by sorry
