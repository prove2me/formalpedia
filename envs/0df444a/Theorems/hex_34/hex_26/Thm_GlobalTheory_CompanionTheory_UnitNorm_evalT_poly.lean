-- Prove2me | Theorems.hex_34.hex_26.Thm_GlobalTheory_CompanionTheory_UnitNorm_evalT_poly
-- name    : GlobalTheory.CompanionTheory.UnitNorm.evalT_poly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:22:23.028722+00:00
-- url     : https://prove2.me/theorems/34267ae8-83a8-50ff-9f39-9b628187b9c2
-- title:
--   Unit Norm: eval T poly
-- statement:
--   The Unit Norm construction uses the eval T poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapIntegralProperty.lean#L44-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapIntegralProperty.lean#L44-L60

import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_b6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapIntegralProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNorm
open PositivityTheory.Rg.Tf.Loc
noncomputable section
variable {O O' E : Type} [CommRing O] [CommRing O'] [Algebra O O'] [Field E] [Algebra O E]
  {n : ℕ}

theorem GlobalTheory.CompanionTheory.UnitNorm.evalT_poly (j : O' →ₐ[O] E) (P : O[X]) (M : Matrix (Fin n) (Fin n) E)
    (hM : aeval M P = 0) (S : Subring E) (hS : ∀ x, j x ∈ S) (t : O' ⊗[O] AdjoinRoot P) :
    ∃ p : E[X], evalT j P M hM t = aeval M p ∧ ∀ i, p.coeff i ∈ S := by sorry
