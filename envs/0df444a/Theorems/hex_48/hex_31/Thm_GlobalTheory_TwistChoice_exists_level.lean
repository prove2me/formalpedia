-- Prove2me | Theorems.hex_48.hex_31.Thm_GlobalTheory_TwistChoice_exists_level
-- name    : GlobalTheory.TwistChoice.exists_level
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:40:25.076663+00:00
-- url     : https://prove2.me/theorems/4831e120-3f5b-5fd4-b2d9-f39159108ce6
-- title:
--   Twist Choice: exists level
-- statement:
--   The Twist Choice construction uses the exists level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAuxiliaryPlaceFamilyAtLevelMono.lean#L321-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAuxiliaryPlaceFamilyAtLevelMono.lean#L321-L353

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_fd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationPrimitiveRootPrimePowSubOneStatement
import Definitions.hex_77.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelOrderExponentsSmallValuationDeterminaStatement
import Definitions.hex_f5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTameInertiaElementAtAuxiliaryPrime
import Definitions.hex_0c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissibleStatement
import Definitions.hex_55.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAuxiliaryPlaceFamilyAtLevelMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}

theorem GlobalTheory.TwistChoice.exists_level (i : X.Tw) (R Dd nmax M₀ : ℕ) (I J : Type) [Finite I] [Finite J] (μ : ℕ) (v : J → ℕ)
    (F : ∀ M, M₀ ≤ M → I → MvPolynomial (Fin R ⊕ Fin R) (X.O0 i))
    (f : ∀ M, M₀ ≤ M → J → MvPolynomial (Fin R ⊕ Fin R) (X.O i))
    (hF : ∀ M h x, ∃ m : Fin R ⊕ Fin R →₀ ℕ, m.degree ≤ Dd ∧
      IsDiscreteValuationRing.addVal (X.O0 i) ((F M h x).coeff m) ≤ μ)
    (hf : ∀ M h y, OrdHyp (X.O i) (X.l i) M R nmax (v y) (f M h y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (h : M₀ ≤ M) (k : ℕ) (e : Fin R ⊕ Fin R → ℕ), 1 ≤ k ∧ k ≤ M ∧
      (∀ q, e q < k ∧ (X.l i : ℝ) ^ e q / (Nat.totient (X.l i ^ k) : ℝ) ≤ ε) ∧
      ∀ ζ : (X.Ok i k)ˣ, IsPrimitiveRoot (ζ : X.Ok i k) (X.l i ^ k) →
        (∀ x, MvPolynomial.eval₂ (phiK X i k) (fun q => ((ζ ^ (X.l i ^ e q) : (X.Ok i k)ˣ) : X.Ok i k) - 1) (F M h x) ≠ 0 ∧
          nval (X.Ok i k) (X.l i)
            (MvPolynomial.eval₂ (phiK X i k) (fun q => ((ζ ^ (X.l i ^ e q) : (X.Ok i k)ˣ) : X.Ok i k) - 1) (F M h x)) ≤
            (μ : ℝ) / ((IsDiscreteValuationRing.addVal (X.O0 i) (X.l i : X.O0 i)).toNat : ℝ) + ε) ∧
        ∀ y, MvPolynomial.aeval (fun q => ((ζ ^ (X.l i ^ e q) : (X.Ok i k)ˣ) : X.Ok i k) - 1) (f M h y) ≠ 0 ∧
          nval (X.Ok i k) (X.l i)
            (MvPolynomial.aeval (fun q => ((ζ ^ (X.l i ^ e q) : (X.Ok i k)ˣ) : X.Ok i k) - 1) (f M h y)) ≤
            (v y : ℝ) / ((IsDiscreteValuationRing.addVal (X.O i) (X.l i : X.O i)).toNat : ℝ) + ε := by sorry
