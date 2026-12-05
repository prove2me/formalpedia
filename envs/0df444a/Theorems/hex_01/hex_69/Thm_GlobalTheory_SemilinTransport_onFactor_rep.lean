-- Prove2me | Theorems.hex_01.hex_69.Thm_GlobalTheory_SemilinTransport_onFactor_rep
-- name    : GlobalTheory.SemilinTransport.onFactor_rep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:38:18.360429+00:00
-- url     : https://prove2.me/theorems/016977af-bd47-5805-899a-ac3c3c83c11c
-- title:
--   Semilin Transport: on Factor rep
-- statement:
--   The Semilin Transport construction uses the on Factor rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemilinearActionDualWeylTensor.lean#L125-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemilinearActionDualWeylTensor.lean#L125-L140

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearActionDualWeylTensor
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SemilinTransport
open MvPolynomial
variable {R : Type} [CommRing R] {ι : Type} (N : ℕ) (mu : ι → ℕ → ℕ)

theorem GlobalTheory.SemilinTransport.onFactor_rep (g : R ≃+* R) (u : GL (Fin N) R)
    (hu : ∀ a b, g ((u : Matrix (Fin N) (Fin N) R) a b) = (u : Matrix (Fin N) (Fin N) R) a b) (ν : Fin N → ℕ)
    (f : Formalism.GradedWeylDivisibility.dualWeyl R N N ν) :
    onFactor (g : R →+* R) N N ν (Formalism.UG.dualWeylRep R N N ν u f) =
      Formalism.UG.dualWeylRep R N N ν u (onFactor (g : R →+* R) N N ν f) := by sorry
