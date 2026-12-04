-- Prove2me | Theorems.hex_38.hex_fb.Thm_GlobalTheory_Proof_EigenvalueCoprimeConjugation_strong_iff
-- name    : GlobalTheory.Proof.EigenvalueCoprimeConjugation.strong_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:17.28358+00:00
-- url     : https://prove2.me/theorems/38fbc90f-f6a6-568b-b96c-f0d6c3b7a752
-- title:
--   Eigenvalue Coprime Conjugation: strong iff
-- statement:
--   The Eigenvalue Coprime Conjugation construction uses the strong iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenvalueCoprimeConjugation.lean#L228-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenvalueCoprimeConjugation.lean#L228-L237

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
variable (D : D7)

theorem GlobalTheory.Proof.EigenvalueCoprimeConjugation.strong_iff : TameAtTypePrimeStrong D ↔ TameGeneratorAtTypePrime D ∧
    ∀ (σ : D.what₂.FT) (i : D.nd.Loc) (k : Fin 2), Guard D σ i k → ∀ (v : D.nd.PlG k)
      (s : G D.host.E D.nd.Om), IsWildAtType D k v s → D.ntypes.rbar σ (D.nd.w i) s = 1 := by sorry
