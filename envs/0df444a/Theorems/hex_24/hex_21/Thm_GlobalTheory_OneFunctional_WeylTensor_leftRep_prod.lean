-- Prove2me | Theorems.hex_24.hex_21.Thm_GlobalTheory_OneFunctional_WeylTensor_leftRep_prod
-- name    : GlobalTheory.OneFunctional.WeylTensor.leftRep_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:07:16.953873+00:00
-- url     : https://prove2.me/theorems/242178a4-8a0d-525e-bb6e-8f32c6f8fbc1
-- title:
--   Weyl Tensor: left Rep prod
-- statement:
--   The Weyl Tensor construction uses the left Rep prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterIrrIsoWeylRep.lean#L92-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterIrrIsoWeylRep.lean#L92-L106

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_e3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPiTensorMvPolynomialProdEquivStatement
import Definitions.hex_1a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterIrrIsoWeylRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
open GlobalTheory GlobalTheory.OneFunctional GlobalTheory.OneFunctional.WeylTensor
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.OneFunctional.WeylTensor.leftRep_prod (n : ℕ) (g : UG ι n) (f : ι → MvPolynomial (Fin n × Fin n) ℂ) :
    leftRep n g (∏ τ, rename (Prod.mk τ) (f τ)) =
      ∏ τ, rename (Prod.mk τ) (Formalism.GradedWeylDivisibility.rowAct ℂ (n := n) (g τ).1ᵀ (f τ)) := by sorry
