-- Prove2me | Theorems.hex_19.hex_91.Thm_GlobalTheory_OneFunctional_WeylTensor_outer_irr_iso_weylRep
-- name    : GlobalTheory.OneFunctional.WeylTensor.outer_irr_iso_weylRep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:07:08.238363+00:00
-- url     : https://prove2.me/theorems/19915b45-526b-5a21-8fa1-e067f4fb5770
-- title:
--   Weyl Tensor: outer irr iso weyl Rep
-- statement:
--   The Weyl Tensor construction uses the outer irr iso weyl Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterIrrIsoWeylRep.lean#L215-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterIrrIsoWeylRep.lean#L215-L269

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_e3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPiTensorMvPolynomialProdEquivStatement
import Definitions.hex_1a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterIrrIsoWeylRep
import Theorems.hex_f5.hex_d5.Thm_GlobalTheory_OneFunctional_Iso_outer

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

theorem GlobalTheory.OneFunctional.WeylTensor.outer_irr_iso_weylRep (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : 0 < n) (lam : ι → ℕ → ℤ)
    (μ : ι → DomWeight n) (h : ∀ τ (i : Fin n), (μ τ).w i = lam τ i) :
    Iso (outer fun τ => irr n (μ τ)) (weylRep n lam) := by sorry
