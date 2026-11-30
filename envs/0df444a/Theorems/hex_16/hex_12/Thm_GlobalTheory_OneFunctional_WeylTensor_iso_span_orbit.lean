-- Prove2me | Theorems.hex_16.hex_12.Thm_GlobalTheory_OneFunctional_WeylTensor_iso_span_orbit
-- name    : GlobalTheory.OneFunctional.WeylTensor.iso_span_orbit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:07:06.485352+00:00
-- url     : https://prove2.me/theorems/1612de9f-e9d1-5246-8419-ebd570baed7b
-- title:
--   Weyl Tensor: iso span orbit
-- statement:
--   The Weyl Tensor construction uses the iso span orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterIrrIsoWeylRep.lean#L60-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterIrrIsoWeylRep.lean#L60-L88

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_e3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPiTensorMvPolynomialProdEquivStatement
import Definitions.hex_1a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterIrrIsoWeylRep
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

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

theorem GlobalTheory.OneFunctional.WeylTensor.iso_span_orbit {G V W : Type} [Monoid G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (χ : G →* ℂˣ) (j : V →ₗ[ℂ] W) (hj : Function.Injective j)
    (he : ∀ g x, j (ρ g x) = (χ g : ℂ) • σ g (j x)) (v : V)
    (hv : Submodule.span ℂ (Set.range fun g : G => ρ g v) = ⊤) (w : W) (hw : j v = w) :
    Iso ρ (twist χ (Representation.subrepresentation σ (Submodule.span ℂ (Set.range fun g : G => σ g w))
      (span_orbit_le σ w))) := by sorry
