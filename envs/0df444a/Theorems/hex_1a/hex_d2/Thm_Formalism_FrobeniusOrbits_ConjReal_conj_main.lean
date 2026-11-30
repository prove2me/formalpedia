-- Prove2me | Theorems.hex_1a.hex_d2.Thm_Formalism_FrobeniusOrbits_ConjReal_conj_main
-- name    : Formalism.FrobeniusOrbits.ConjReal.conj_main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T13:52:58.69287+00:00
-- url     : https://prove2.me/theorems/1ad281bc-33f4-4a02-877f-95f737ea0856
-- title:
--   Conj Real: conj main
-- statement:
--   The Conj Real construction uses the conj main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ConjReal.lean#L24-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/ConjReal.lean#L24-L45

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_34.hex_7c.Def_Formalism_TameInertiaTowers_CentralOrderTwo_ConjEqInvOfPowEqOne
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_JumpSets
import Definitions.hex_6a.hex_d7.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ConjReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open Formalism Formalism.FrobeniusOrbits
open Formalism.TwoAdicCyclotomicDecomposition
open Formalism.FrobeniusOrbits.ConjReal
variable {e q d : ℕ} {L : Type} [Field L] [NumberField L] {ζ a b : L}

theorem Formalism.FrobeniusOrbits.ConjReal.conj_main (hGal : HostGalois) (hSpec : HostGalSpec) (hqd : HypOdd q d)
    (h : IsLayer (e + 2) q d ζ a b) :
    ∃ (τ : L ≃ₐ[ℚ] L) (σc : hostE ζ a b ≃ₐ[ℚ] hostE ζ a b),
      galMap h.1 a b τ = JJ (e + 2) ∧ (∀ x : hostE ζ a b, ((σc x : hostE ζ a b) : L) = τ x) ∧
      galE e ζ a b σc = cc e ∧
      ∀ (φ : hostE ζ a b →+* ℂ) (x : hostE ζ a b), φ (σc x) = starRingEnd ℂ (φ x) := by sorry
