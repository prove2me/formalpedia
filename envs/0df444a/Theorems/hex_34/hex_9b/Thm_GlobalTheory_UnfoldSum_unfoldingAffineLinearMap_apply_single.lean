-- Prove2me | Theorems.hex_34.hex_9b.Thm_GlobalTheory_UnfoldSum_unfoldingAffineLinearMap_apply_single
-- name    : GlobalTheory.UnfoldSum.unfoldingAffineLinearMap_apply_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:59.814977+00:00
-- url     : https://prove2.me/theorems/349b166c-46b9-52e0-864d-1aba8a686f44
-- title:
--   Unfold Sum: unfolding Affine Linear Map apply single
-- statement:
--   The Unfold Sum construction uses the unfolding Affine Linear Map apply single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldingIntegralEqFiniteSumOverNumberField.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldingIntegralEqFiniteSumOverNumberField.lean#L49-L54

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_e5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralPeriodicCompactSupportEqFiniteSumStatement
import Definitions.hex_e8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralEqFiniteSumOverNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.UnfoldSum
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}

theorem GlobalTheory.UnfoldSum.unfoldingAffineLinearMap_apply_single (x₀ : (Fin n' → E) →ₗ[E] (Fin n → E)) (t : Loc.FC n' (c + 1) n c → E) (i : Fin (n + c))
    (j : Fin (n' + (c + 1))) :
    Loc.xx1 x₀ t (Pi.single j 1) i = if hf : Loc.IsFree n' n c i.1 j.1 then t ⟨(i, j), hf⟩
      else if hs : j.1 < n' then (if hl : i.1 < n then LinearMap.toMatrix' x₀ ⟨i.1, hl⟩ ⟨j.1, hs⟩ else 0)
      else if i.1 = n + (j.1 - n') then 1 else 0 := by sorry
