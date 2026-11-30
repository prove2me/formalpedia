-- Prove2me | Theorems.hex_30.hex_33.Thm_GlobalTheory_OneFunctional_WeylTensor_span_orbit_outer
-- name    : GlobalTheory.OneFunctional.WeylTensor.span_orbit_outer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:24:55.289722+00:00
-- url     : https://prove2.me/theorems/3033113c-3589-4213-8dc3-10abd24255eb
-- title:
--   Weyl Tensor: span orbit outer
-- statement:
--   The Weyl Tensor construction uses the span orbit outer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterIrrIsoWeylRep.lean#L22-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterIrrIsoWeylRep.lean#L22-L58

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

theorem GlobalTheory.OneFunctional.WeylTensor.span_orbit_outer {ι G : Type} [Fintype ι] [Monoid G] {V : ι → Type} [∀ τ, AddCommGroup (V τ)] [∀ τ, Module ℂ (V τ)]
    (ρ : ∀ τ, Representation ℂ G (V τ)) (v : ∀ τ, V τ)
    (h : ∀ τ, Submodule.span ℂ (Set.range fun g : G => ρ τ g (v τ)) = ⊤) :
    Submodule.span ℂ (Set.range fun g : ι → G => outer ρ g (PiTensorProduct.tprod ℂ v)) = ⊤ := by sorry
