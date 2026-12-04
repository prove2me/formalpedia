-- Prove2me | Theorems.hex_29.hex_a0.Thm_GlobalTheory_LFCompare_scalar_eq_of_diag
-- name    : GlobalTheory.LFCompare.scalar_eq_of_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:21:14.606597+00:00
-- url     : https://prove2.me/theorems/29a04ec8-836c-549e-ad87-4e16f610115a
-- title:
--   LFCompare: scalar eq of diag
-- statement:
--   The LFCompare construction uses the scalar eq of diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIoLFRecIff.lean#L285-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsIoLFRecIff.lean#L285-L334

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqZeroOfMul
import Definitions.hex_da.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIoLFRecIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField MvPolynomial Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.LFCompare.scalar_eq_of_diag {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ φ : GL (Fin n) E →* Module.End K V) (w : V) (hw0 : w ≠ 0) (cga vac : Matrix (Fin n) (Fin n) E → K)
    (hsm' : ∀ γ (h : γᴴ * γ = 1) v, ρ (uGL γ h) v = cga γ • φ (uGL γ h) v)
    (hdiag : ∀ t : Fin n → E, (∀ i, star (t i) * t i = 1) → cga (Matrix.diagonal t) = vac (Matrix.diagonal t))
    (hdet : ∀ γ δ, γ.det = δ.det → vac γ = vac δ) (hvm : ∀ γ δ, vac (γ * δ) = vac γ * vac δ) (hv1 : vac 1 ≠ 0)
    (hrat : ∀ (Γ : ℚ → Matrix (Fin n) (Fin n) E) (hΓ : ∀ s, (Γ s)ᴴ * Γ s = 1),
      (∀ (σ : E →+* K) i j, (fun s => σ (Γ s i j)) ∈ ratFn K) → (fun s => vac (Γ s)) ∈ ratFn K ∧
        ∀ ℓ : V →ₗ[K] K, (fun s => ℓ (ρ (uGL _ (hΓ s)) w)) ∈ ratFn K ∧ (fun s => ℓ (φ (uGL _ (hΓ s)) w)) ∈ ratFn K)
    (γ : Matrix (Fin n) (Fin n) E) (hγ : γᴴ * γ = 1) : cga γ = vac γ := by sorry
