-- Prove2me | solution 1 for Formalism.L2.Col.HCCloud.ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:13:56.853557+00:00
-- url     : https://prove2.me/submissions/3e1a1e40-2b08-4aff-9905-5d4f95c4d810

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_Columns_BrwLastNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLattices.TraceIntegrality
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
variable {W}
namespace Formalism.L2.Col
namespace HCCloud
theorem _root_.solution {u : Pr.Word} {S : ℝ} (h : HCCloud W u S) (τ : X.Tau) (hτ : τ ∉ W.tops) :
    -(1 / 2 : ℝ) ≤ (((W.hc u τ).u (kLast R) : ℚ) : ℝ) ∧ (((W.hc u τ).u (kFirst R) : ℚ) : ℝ) ≤ 3 * S := by
  constructor
  · rw [h.last τ hτ]
    have := (h.v_cloud τ hτ ⟨R.k - 2, by have := R.m_add_three_le_k; omega⟩).1
    linarith
  · have h1 := h.first τ hτ
    have h2 := (h.v_cloud τ hτ ⟨0, by have := R.m_add_three_le_k; omega⟩).2
    linarith
end HCCloud
end Formalism.L2.Col
