-- Prove2me | Theorems.hex_1a.hex_2b.Thm_GlobalTheory_Proof_EigenvalueCoprimeConjugation_conj_of_coprime
-- name    : GlobalTheory.Proof.EigenvalueCoprimeConjugation.conj_of_coprime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:43:54.180636+00:00
-- url     : https://prove2.me/theorems/1a2b4bf1-41a3-5197-b82f-cbd0bacb09d9
-- title:
--   Eigenvalue Coprime Conjugation: conj of coprime
-- statement:
--   The Eigenvalue Coprime Conjugation construction uses the conj of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenvalueCoprimeConjugation.lean#L13-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenvalueCoprimeConjugation.lean#L13-L56

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TameEigenvaluesTypePrimes
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueCoprimeConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.EigenvalueCoprimeConjugation
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual Formalism.CyclotomicNorms ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.TameLabels GlobalTheory.WeilDeligne GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes

theorem GlobalTheory.Proof.EigenvalueCoprimeConjugation.conj_of_coprime {Γ : Type*} [Group Γ] (P : Subgroup Γ) [Finite P] (a b : Γ) (n : ℕ)
    (hP : ∀ x ∈ P, a * x * a⁻¹ ∈ P) (hn : (Nat.card P).Coprime n) (ha : a ^ n = 1) (hb : b ^ n = 1)
    (hab : b * a⁻¹ ∈ P) : ∃ u ∈ P, u * a * u⁻¹ = b := by sorry
