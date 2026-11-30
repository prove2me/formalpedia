-- Prove2me | Theorems.hex_26.hex_f8.Thm_UpperTheory_V_Z_Sym_Tf_trace_Vg
-- name    : UpperTheory.V.Z.Sym.Tf.trace_Vg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:29:52.392667+00:00
-- url     : https://prove2.me/theorems/26f8bf73-71b1-4c9f-9507-d239a756ec0f
-- title:
--   Tf: trace Vg
-- statement:
--   The Tf construction uses the trace Vg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/TraceFormulaEigenvalues/TraceNil.lean#L83-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/TraceFormulaEigenvalues/TraceNil.lean#L83-L129

import Mathlib
import Definitions.hex_e6.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceNil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Tf
variable {Λ M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]

theorem UpperTheory.V.Z.Sym.Tf.trace_Vg {u : Λ → End ℂ M} (hc : ∀ a b, Commute (u a) (u b)) (χ : Λ → ℂ) (Θ : End ℂ M) (σ : Λ → Λ)
    (hΘ : Set.MapsTo Θ (Vg u χ) (Vg u χ)) (h : ∀ a, ∀ v ∈ Vg u χ, Θ (u a v) = u (σ a) (Θ v)) (hχ : ∀ a, χ (σ a) = χ a) (a : Λ)
    (h' : Set.MapsTo (u a * Θ) (Vg u χ) (Vg u χ)) :
    LinearMap.trace ℂ (Vg u χ) ((u a * Θ).restrict h') = LinearMap.trace ℂ (Vg u χ) (Θ.restrict hΘ) * χ a := by sorry
