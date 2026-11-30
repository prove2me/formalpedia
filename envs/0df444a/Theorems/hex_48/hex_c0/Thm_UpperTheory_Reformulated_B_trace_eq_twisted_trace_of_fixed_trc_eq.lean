-- Prove2me | Theorems.hex_48.hex_c0.Thm_UpperTheory_Reformulated_B_trace_eq_twisted_trace_of_fixed_trc_eq
-- name    : UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.trc_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:32.276547+00:00
-- url     : https://prove2.me/theorems/48c0fdca-e7ac-52ff-abea-54fa46605fe1
-- title:
--   trace eq twisted trace of fixed: trc eq
-- statement:
--   The trace eq twisted trace of fixed construction uses the trc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CharacterEigenspaceAddMem.lean#L206-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CharacterEigenspaceAddMem.lean#L206-L294

import Mathlib
import Definitions.hex_70.hex_fa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CharacterEigenspaceAddMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical

theorem UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.trc_eq :
    ∀ {G V : Type} [inst : Group G] [inst_1 : TopologicalSpace G] [IsTopologicalGroup G] [inst_3 : AddCommGroup V]
      [inst_4 : _root_.Module ℂ V] (ρ : Representation ℂ G V) (K I : Subgroup G),
      IsOpen (↑K : Set G) →
        IsCompact (↑K : Set G) →
          IsOpen (↑I : Set G) →
            IsCompact (↑I : Set G) →
              I ≤ K →
                ∀ (x : G) (f : G → ℂ),
                  (∀ (y : G), f y = if ∃ a ∈ I, ∃ b ∈ I, y = a * x * b then (1 : ℂ) else (0 : ℂ)) →
                    FiniteDimensional ℂ ↥(UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.fixed ρ I) →
                      UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.trc ρ K f = UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.twTr ρ K I f LinearMap.id := by sorry
